# 围长趋于无穷的图与偶距离点对

《Written on the Wall》第 111 号附注在记载 Shearer 的 1988 年猜想时，也问围长变大时偶距离点对的比例会如何。这里构造连通简单图，使围长趋于无穷、偶距离点对比例同时趋于零。距离取最短路长度。点对有序，包含距离为零的对角项。[原题附注](https://independencenumber.wordpress.com/wp-content/uploads/2012/08/wow-july2004.pdf#page=47)

主定理 `ShearerHighGirth.shearer_high_girth` 对任意自然数 `k` 与 `girthBound` 构造有限连通简单图，所有环的长度至少为 `girthBound`，且 `k` 倍偶距离点对数严格小于顶点数的平方。论文给出同一构造的精确围长，并补充无三角图的逐阶上界。

- [中文论文](ShearerHighGirth.pdf)
- [LaTeX 源稿](ShearerHighGirth.tex) 可用 LuaLaTeX 编译。
- [Lean 源码](ShearerHighGirth.lean)

Delorme 的 1985 年极性商图已足以推出无三角图上的定性极限。《Written on the Wall》第 48 页也指出接近 Moore 界的图可用于这一方向。本仓库处理的是围长同时增长的情形。在公开论文和代码检索中未发现此前明确给出这一同时极限结论的资料。[第 48 页附注](https://independencenumber.wordpress.com/wp-content/uploads/2012/08/wow-july2004.pdf#page=48) · [Delorme 论文](https://doi.org/10.1016/S0195-6698(85)80043-3)

## 复验

把源码复制到使用 Lean 4.21.0 的 Mathlib [v4.21.0](https://github.com/leanprover-community/mathlib4/tree/v4.21.0) 项目中，在项目根目录运行以下命令。

```sh
lake exe cache get
lake env lean -DwarningAsError=true ShearerHighGirth.lean
```

源码最后打印主定理的公理依赖。验证结果为 `propext`、`Classical.choice` 和 `Quot.sound`。
