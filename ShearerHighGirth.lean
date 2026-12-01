import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Large girth and small even-distance density, from the question after
Graffiti 111. -/

namespace ShearerHighGirth

open SimpleGraph

abbrev Arc (n L : ℕ) := Fin n × Fin n × Fin (L+1)
abbrev Vertex (n L B : ℕ) := Fin n ⊕ ((Fin n × Fin B) ⊕ Arc n L)

def core (i : Fin n) : Vertex n L B := .inl i
def leaf (i : Fin n) (k : Fin B) : Vertex n L B := .inr (.inl (i,k))
def inner (i j : Fin n) (k : Fin (L+1)) : Vertex n L B := .inr (.inr (i,j,k))

def endAdj (i : Fin n) (x : Arc n L) : Prop :=
  (i = x.1 ∧ x.2.2.val = 0) ∨ (i = x.2.1 ∧ x.1 ≠ i ∧ x.2.2.val = L)

def adjacency (x y : Vertex n L B) : Prop :=
  match x, y with
  | .inl i, .inr (.inl (j,_)) => i = j
  | .inr (.inl (j,_)), .inl i => i = j
  | .inl i, .inr (.inr a) => endAdj i a
  | .inr (.inr a), .inl i => endAdj i a
  | .inr (.inr a), .inr (.inr b) =>
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧
    (a.2.2.val + 1 = b.2.2.val ∨ b.2.2.val + 1 = a.2.2.val)
  | _, _ => False

def graph (n L B : ℕ) : SimpleGraph (Vertex n L B) where
  Adj := adjacency
  symm := by
    rintro (a | a | a) (b | b | b) <;> simp only [adjacency] <;> aesop
  loopless := by
    rintro (a | a | a) <;> simp [adjacency]

private theorem inner_step (i j : Fin n) {a b : Fin (L+1)} (hab : a.val + 1 = b.val) :
    (graph n L B).Adj (inner i j a) (inner i j b) := ⟨rfl, rfl, Or.inl hab⟩

private theorem first_adj (i j : Fin n) :
    (graph n L B).Adj (core i) (inner i j 0) := Or.inl ⟨rfl, rfl⟩

private theorem last_adj {i j : Fin n} (hij : i ≠ j) :
    (graph n L B).Adj (inner i j (Fin.last L)) (core j) :=
  Or.inr ⟨rfl, hij, rfl⟩

private theorem leaf_adj (i : Fin n) (k : Fin B) :
    (graph n L B).Adj (leaf i k) (core i) := rfl

private def innerWalk (i j : Fin n) (a d : ℕ) (h : a+d ≤ L) :
    (graph n L B).Walk (inner i j ⟨a, by omega⟩) (inner i j ⟨a+d, by omega⟩) :=
  match d with
  | 0 => .nil
  | d+1 =>
    (Walk.cons (inner_step (B := B) i j rfl)
      (innerWalk i j (a+1) d (by omega))).copy rfl
      (by apply congrArg (inner i j); apply Fin.ext; simp only [Fin.val_mk]; omega)

private theorem innerWalk_length (i j : Fin n) (a d : ℕ) (h : a+d ≤ L) :
    (innerWalk (B := B) i j a d h).length = d := by
  induction d generalizing a with
  | zero => rw [innerWalk]; rfl
  | succ d ih =>
    rw [innerWalk, Walk.length_copy, Walk.length_cons, ih]

private def coreWalk {i j : Fin n} (hij : i ≠ j) :
    (graph n L B).Walk (core i) (core j) := by
  have hLast : (graph n L B).Adj (inner i j ⟨0+L, by omega⟩) (core j) := by
    exact Or.inr ⟨rfl, hij, Nat.zero_add L⟩
  exact .cons (first_adj i j) ((innerWalk i j 0 L (by omega)).concat hLast)

private theorem coreWalk_length {i j : Fin n} (hij : i ≠ j) :
    (coreWalk (L := L) (B := B) hij).length = L+2 := by
  simp [coreWalk, Walk.length_concat, innerWalk_length]

private def crossLeafWalk {i j : Fin n} (hij : i ≠ j) (a b : Fin B) :
    (graph n L B).Walk (leaf i a) (leaf j b) :=
  .cons (leaf_adj i a) ((coreWalk hij).concat (leaf_adj j b).symm)

private theorem crossLeafWalk_length {i j : Fin n} (hij : i ≠ j) (a b : Fin B) :
    (crossLeafWalk (L := L) hij a b).length = L+4 := by
  simp [crossLeafWalk, Walk.length_concat, coreWalk_length, Nat.add_assoc]

private theorem reachable_core (i j : Fin n) :
    (graph n L B).Reachable (core i) (core j) := by
  by_cases h : i = j
  · subst j
    exact ⟨.nil⟩
  · exact ⟨coreWalk h⟩

theorem connected (hn : 0 < n) : (graph n L B).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let z : Fin n := ⟨0, hn⟩
  refine ⟨core z, ?_⟩
  rintro (i | ⟨i,k⟩ | ⟨i,j,k⟩)
  · exact reachable_core z i
  · exact (reachable_core z i).trans (leaf_adj i k).symm.reachable
  · exact (reachable_core z i).trans
      ⟨.cons (first_adj i j)
        ((innerWalk (L := L) (B := B) i j 0 k.val (by have := k.isLt; omega)).copy rfl
          (by apply congrArg (inner i j); apply Fin.ext; exact Nat.zero_add _))⟩

private def height (i : Fin n) (x : Vertex n L B) : ℕ :=
  match x with
  | .inl j => if j = i then 1 else L+3
  | .inr (.inl (j,_)) => if j = i then 0 else L+4
  | .inr (.inr (a,b,k)) =>
    if a = i then k.val+2 else if b = i then L+2-k.val else L+3

private theorem height_step (i : Fin n) {x y : Vertex n L B} (h : (graph n L B).Adj x y) :
    height i y ≤ height i x + 1 := by
  rcases x with (a | ⟨a,k⟩ | ⟨a,b,k⟩) <;>
    rcases y with (c | ⟨c,l⟩ | ⟨c,d,l⟩) <;>
    simp only [graph, adjacency, endAdj] at h <;> try contradiction
  · subst c
    simp only [height]
    split_ifs <;> omega
  · rcases h with ⟨rfl, hk⟩ | ⟨rfl, hne, hk⟩
    · simp only [height]
      split_ifs <;> simp_all
    · simp only [height]
      split_ifs <;> simp_all
  · subst c
    simp only [height]
    split_ifs <;> omega
  · rcases h with ⟨rfl, hk⟩ | ⟨rfl, hne, hk⟩
    · simp only [height]
      split_ifs <;> simp_all
    · simp only [height]
      split_ifs <;> simp_all
  · rcases h with ⟨rfl, rfl, hs⟩
    simp only [height]
    split_ifs <;> omega

private theorem height_walk (i : Fin n) {x y : Vertex n L B}
    (p : (graph n L B).Walk x y) : height i y ≤ height i x + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := height_step i h
    simp only [Walk.length_cons]
    omega

theorem crossLeafDistance {i j : Fin n} (hij : i ≠ j) (a b : Fin B) :
    (graph n L B).dist (leaf i a) (leaf j b) = L+4 := by
  let p := crossLeafWalk (L := L) hij a b
  have hd := (graph n L B).dist_le p
  change _ ≤ (crossLeafWalk hij a b).length at hd
  rw [crossLeafWalk_length] at hd
  obtain ⟨q, hq⟩ :=
    (show (graph n L B).Reachable (leaf i a) (leaf j b) from ⟨p⟩).exists_walk_length_eq_dist
  have hLower := height_walk i q
  have hFrom : height i (leaf (L := L) i a) = 0 := by simp [height, leaf]
  have hTo : height i (leaf (L := L) j b) = L+4 := by simp [height, leaf, hij.symm]
  rw [hFrom, hTo, hq, Nat.zero_add] at hLower
  exact le_antisymm hd hLower

private def previous (i j : Fin n) (k : Fin (L+1)) : Vertex n L B :=
  if k.val = 0 then core i else inner i j ⟨k.val-1, by have := k.isLt; omega⟩

private def following (i j : Fin n) (k : Fin (L+1)) : Vertex n L B :=
  if hk : k.val = L then core j else inner i j ⟨k.val+1, by have := k.isLt; omega⟩

private theorem inner_neighbors (i j : Fin n) (k : Fin (L+1)) :
    (graph n L B).neighborSet (inner i j k) ⊆ {previous i j k, following i j k} := by
  rintro (a | ⟨a,b⟩ | ⟨a,b,l⟩) hx
  · change endAdj a (i,j,k) at hx
    rcases hx with ⟨rfl, hk⟩ | ⟨rfl, _, hk⟩
    · change k.val = 0 at hk
      exact Set.mem_insert_iff.mpr (Or.inl (by rw [previous, if_pos hk]; rfl))
    · change k.val = L at hk
      exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
        (by rw [following, dif_pos hk]; rfl))
  · exact hx.elim
  · change i = a ∧ j = b ∧ (k.val+1=l.val ∨ l.val+1=k.val) at hx
    rcases hx with ⟨rfl, rfl, hnext | hprev⟩
    · have hle := l.isLt
      have hk : k.val ≠ L := by omega
      apply Set.mem_insert_of_mem
      apply Set.mem_singleton_iff.mpr
      rw [following, dif_neg hk]
      apply congrArg (inner i j)
      apply Fin.ext
      exact hnext.symm
    · have hk : k.val ≠ 0 := by omega
      apply Set.mem_insert_iff.mpr
      left
      rw [previous, if_neg hk]
      apply congrArg (inner i j)
      apply Fin.ext
      simp only [Fin.val_mk]
      omega

private theorem leaf_not_on_cycle {u : Vertex n L B} {p : (graph n L B).Walk u u}
    (hc : p.IsCycle) (i : Fin n) (k : Fin B) : leaf i k ∉ p.support := by
  intro hm
  have hsmall : p.toSubgraph.neighborSet (leaf i k) ⊆ {core i} := by
    rintro (a | ⟨a,b⟩ | ⟨a,b,l⟩) ha
    · have hg := p.toSubgraph.adj_sub ha
      change a = i at hg
      subst a
      exact Set.mem_singleton _
    · exact (p.toSubgraph.adj_sub ha).elim
    · exact (p.toSubgraph.adj_sub ha).elim
  have htwo := hc.ncard_neighborSet_toSubgraph_eq_two hm
  have hone := Set.ncard_le_ncard hsmall
  simp [htwo] at hone

private theorem cycle_all_neighbors_of_inner
    {u : Vertex n L B} {p : (graph n L B).Walk u u}
    (hc : p.IsCycle) {i j : Fin n} {k : Fin (L+1)} (hm : inner i j k ∈ p.support)
    {v : Vertex n L B} (hv : (graph n L B).Adj (inner i j k) v) : v ∈ p.support := by
  have hsmall : ((graph n L B).neighborSet (inner i j k)).ncard ≤ 2 :=
    (Set.ncard_le_ncard (inner_neighbors i j k)).trans
      (by simpa using Set.ncard_insert_le (previous i j k : Vertex n L B) {following i j k})
  have htwo := hc.ncard_neighborSet_toSubgraph_eq_two hm
  have heq := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset (inner i j k))
    (hsmall.trans htwo.ge)
  have hv' : v ∈ p.toSubgraph.neighborSet (inner i j k) := heq ▸ hv
  exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hv'.symm)

private theorem cycle_has_inner {u : Vertex n L B} {p : (graph n L B).Walk u u}
    (hc : p.IsCycle) : ∃ i j k, inner i j k ∈ p.support := by
  have hstart := p.mem_verts_toSubgraph.mp p.start_mem_verts_toSubgraph
  rcases u with (i | ⟨i,k⟩ | ⟨i,j,k⟩)
  · have hpos : 0 < p.length := by have := hc.three_le_length; omega
    have ha := p.adj_getVert_succ (i := 0) hpos
    rw [p.getVert_zero] at ha
    have hm := p.getVert_mem_support 1
    change (graph n L B).Adj (core i) (p.getVert 1) at ha
    generalize p.getVert 1 = v at hm ha
    rcases v with (j | ⟨j,l⟩ | ⟨j,k,l⟩)
    · exact ha.elim
    · exact (leaf_not_on_cycle hc j l hm).elim
    · exact ⟨j,k,l,hm⟩
  · exact (leaf_not_on_cycle hc i k hstart).elim
  · exact ⟨i,j,k,hstart⟩

private theorem cycle_full_arc {u : Vertex n L B} {p : (graph n L B).Walk u u}
    (hc : p.IsCycle) {i j : Fin n} {k : Fin (L+1)} (hm : inner i j k ∈ p.support) :
    ∀ l : Fin (L+1), inner i j l ∈ p.support := by
  have fwd (a d : ℕ) (h : a+d ≤ L) :
      inner i j ⟨a, by omega⟩ ∈ p.support →
      inner i j ⟨a+d, by omega⟩ ∈ p.support := by
    induction d with
    | zero => intro hx; simpa using hx
    | succ d ih =>
      intro hx
      exact cycle_all_neighbors_of_inner hc (ih (by omega) hx)
        (inner_step i j (by rfl))
  have bwd (a d : ℕ) (h : a+d ≤ L) :
      inner i j ⟨a+d, by omega⟩ ∈ p.support →
      inner i j ⟨a, by omega⟩ ∈ p.support := by
    induction d with
    | zero => intro hx; simpa using hx
    | succ d ih =>
      intro hx
      exact ih (by omega)
        (cycle_all_neighbors_of_inner hc hx (inner_step i j (by rfl)).symm)
  intro l
  have hk := k.isLt
  have hl := l.isLt
  by_cases hkl : k ≤ l
  · have he : k.val + (l.val-k.val) = l.val := Nat.add_sub_of_le hkl
    have hgoal := fwd k.val (l.val-k.val) (by omega) hm
    convert hgoal using 2
    exact (Fin.ext he).symm
  · have hlk : l.val ≤ k.val := by simpa using (le_of_not_ge hkl)
    have he : l.val + (k.val-l.val) = k.val := Nat.add_sub_of_le hlk
    apply bwd l.val (k.val-l.val) (by omega)
    convert hm using 2
    exact Fin.ext he

/-- Any cycle forces an entire arc into its support, giving the required
girth lower bound. -/
theorem no_short_cycle {u : Vertex n L B} {p : (graph n L B).Walk u u}
    (hc : p.IsCycle) : L ≤ p.length := by
  classical
  obtain ⟨i,j,k,hm⟩ := cycle_has_inner hc
  let s := (Finset.univ : Finset (Fin (L+1))).image (inner (B := B) i j)
  have hs : s.card = L+1 := by
    dsimp [s]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      simpa [inner] using h
  have hsub : s ⊆ p.support.toFinset := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (cycle_full_arc hc hm l)
  have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le p.support)
  rw [hs, Walk.length_support] at hcard
  omega

/-- Ordered even-distance pairs, including the diagonal. -/
noncomputable def evenPairs (n L B : ℕ) : Finset (Vertex n L B × Vertex n L B) := by
  classical
  exact Finset.univ.filter fun p => Even ((graph n L B).dist p.1 p.2)

private def nonLeaf (n L B : ℕ) : Finset (Vertex n L B) :=
  Finset.univ.image (fun p : Fin n ⊕ Arc n L =>
    match p with | .inl i => core i | .inr (i,j,l) => inner i j l)

private noncomputable def sameLeafPairs (n L B : ℕ) : Finset (Vertex n L B × Vertex n L B) := by
  classical
  exact Finset.univ.image (fun p : Fin n × Fin B × Fin B =>
    (leaf (L := L) p.1 p.2.1, leaf (L := L) p.1 p.2.2))

private theorem core_mem_nonLeaf (i : Fin n) : core i ∈ nonLeaf n L B :=
  Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩

private theorem inner_mem_nonLeaf (i j : Fin n) (l : Fin (L+1)) :
    inner i j l ∈ nonLeaf n L B :=
  Finset.mem_image.mpr ⟨Sum.inr (i,j,l), Finset.mem_univ _, rfl⟩

@[simp] theorem card_vertex : Fintype.card (Vertex n L B) = n+(n*B+n*(n*(L+1))) := by
  simp [Vertex, Arc]

private theorem card_evenPairs_le (hL : L % 2 = 1) :
    (evenPairs n L B).card ≤ n*B^2 + 2*(n+n*(n*(L+1)))*Fintype.card (Vertex n L B) := by
  classical
  let A := (nonLeaf n L B) ×ˢ (Finset.univ : Finset (Vertex n L B))
  let D := (Finset.univ : Finset (Vertex n L B)) ×ˢ (nonLeaf n L B)
  let C := sameLeafPairs n L B
  have sub (p : Vertex n L B × Vertex n L B) (hp : p ∈ evenPairs n L B) :
      p ∈ C ∪ (A ∪ D) := by
    have left (hp : p.1 ∈ nonLeaf n L B) : p ∈ C ∪ (A ∪ D) :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩))))
    have right (hp : p.2 ∈ nonLeaf n L B) : p ∈ C ∪ (A ∪ D) :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
        (Finset.mem_product.mpr ⟨Finset.mem_univ _,hp⟩))))
    rcases p with ⟨(i | ⟨i,a⟩ | ⟨i,j,l⟩), y⟩
    · exact left (core_mem_nonLeaf i)
    · rcases y with (j | ⟨j,b⟩ | ⟨j,k,l⟩)
      · exact right (core_mem_nonLeaf j)
      · by_cases hij : i = j
        · subst j
          apply Finset.mem_union.mpr
          left
          unfold C sameLeafPairs
          exact Finset.mem_image.mpr ⟨(i,a,b), Finset.mem_univ _, rfl⟩
        · have he := (Finset.mem_filter.mp hp).2
          change Even ((graph n L B).dist (leaf i a) (leaf j b)) at he
          rw [crossLeafDistance hij a b] at he
          rcases he with ⟨d, hd⟩
          omega
      · exact right (inner_mem_nonLeaf j k l)
    · exact left (inner_mem_nonLeaf i j l)
  have hnonLeaf : (nonLeaf n L B).card ≤ n+n*(n*(L+1)) := by
    apply Finset.card_image_le.trans
    simp [Arc]
  have hC : C.card ≤ n*B^2 := by
    dsimp [C, sameLeafPairs]
    apply Finset.card_image_le.trans
    simp [pow_two]
  have hA : A.card ≤ (n+n*(n*(L+1)))*Fintype.card (Vertex n L B) := by
    dsimp [A]
    rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ hnonLeaf
  have hD : D.card ≤ (n+n*(n*(L+1)))*Fintype.card (Vertex n L B) := by
    dsimp [D]
    rw [Finset.card_product, Finset.card_univ, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hnonLeaf
  calc
    (evenPairs n L B).card ≤ (C ∪ (A ∪ D)).card :=
      Finset.card_le_card (fun _ hp => sub _ hp)
    _ ≤ C.card + (A ∪ D).card := Finset.card_union_le _ _
    _ ≤ C.card + (A.card + D.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ n*B^2 + (((n+n*(n*(L+1)))*Fintype.card (Vertex n L B)) +
      ((n+n*(n*(L+1)))*Fintype.card (Vertex n L B))) :=
      Nat.add_le_add hC (Nat.add_le_add hA hD)
    _ = _ := by simp only [card_vertex]; ring

private theorem normalized_bound (hn : 0 < n) (hL : L % 2 = 1) :
    let B := n*n*(L+2)
    n * (evenPairs n L B).card ≤ 3*(Fintype.card (Vertex n L B))^2 := by
  dsimp only
  let B := n*n*(L+2)
  let N := Fintype.card (Vertex n L B)
  let K := n+n*(n*(L+1))
  have hsize : n*B ≤ N := by
    dsimp only [N]
    rw [card_vertex]
    omega
  have hKB : K ≤ B := by
    calc
      K ≤ n*n+n*(n*(L+1)) := Nat.add_le_add_right (Nat.le_mul_of_pos_right n hn) _
      _ = B := by dsimp [B]; ring
  have hKN : n*K ≤ N := (Nat.mul_le_mul_left n hKB).trans hsize
  calc
    n*(evenPairs n L B).card ≤ n*(n*B^2+2*K*N) :=
      Nat.mul_le_mul_left n (card_evenPairs_le hL)
    _ = (n*B)^2 + 2*(n*K)*N := by ring
    _ ≤ N^2 + 2*N*N := Nat.add_le_add (Nat.pow_le_pow_left hsize 2)
      (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 hKN))
    _ = 3*N^2 := by ring

/-- Graphs with no cycle shorter than an arbitrary prescribed threshold can
have an arbitrarily small fraction of ordered even-distance pairs. -/
theorem shearer_high_girth (k girthBound : ℕ) :
    ∃ n L B : ℕ,
      (graph n L B).Connected ∧
      (∀ (u : Vertex n L B) (p : (graph n L B).Walk u u),
        p.IsCycle → girthBound ≤ p.length) ∧
      k * (evenPairs n L B).card < (Fintype.card (Vertex n L B))^2 := by
  let n := 3*k+3
  let L := 2*girthBound+1
  let B := n*n*(L+2)
  let N := Fintype.card (Vertex n L B)
  have hn : 0 < n := by dsimp [n]; omega
  have hL : L % 2 = 1 := by dsimp [L]; omega
  refine ⟨n,L,B,connected hn,fun _ _ hc => ?_,?_⟩
  · exact (show girthBound ≤ L by dsimp [L]; omega).trans (no_short_cycle hc)
  have hN : 0 < N := by dsimp only [N]; rw [card_vertex]; omega
  have hm := normalized_bound hn hL
  have hstep : n * (k*(evenPairs n L B).card) < n*N^2 := by
    calc
      n*(k*(evenPairs n L B).card) = k*(n*(evenPairs n L B).card) := by ring
      _ ≤ k*(3*N^2) := Nat.mul_le_mul_left k hm
      _ = (3*k)*N^2 := by ring
      _ < n*N^2 := Nat.mul_lt_mul_of_pos_right (by dsimp [n]; omega) (Nat.pow_pos hN)
  exact Nat.lt_of_mul_lt_mul_left hstep

#print axioms shearer_high_girth

end ShearerHighGirth
