# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Three-piece minimum in the Sophie Taeuber-Arp Problem (Roldán, Conjecture 6.3)

## Original statement

    For each integer $n\ge 2$, let $D_3(n)$ be the minimum defect among admissible partitions of the regular triangular-lattice hexagon of side length $n$. Set $x_-=\lfloor n\sqrt{3}\rfloor$ and $x_+=x_-+1$. Prove Roldán's conjecture
    $$
    D_3(n)=
    \begin{cases}
    \mathrm{II}_n(x_-), & n=2,3,\\
    \min\bigl\{\mathrm{II}_n(x_-),\,\mathrm{II}_n(x_+),\,\mathrm{I}_n(x_-,x_+)\bigr\}, & n\ge 4.
    \end{cases}
    $$
    In each case, every admissible partition must have defect at least the displayed value, and some admissible partition must attain it.

## Source or original work

    Érika Roldán, The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds, arXiv:2612.12915v1 (8 December 2026), §6, pp. 24–25, Conjecture 6.3 and Lemma 6.4.

## Definitions and assumptions

    Each side of the regular hexagon lies on a triangular-lattice line. An admissible partition consists of exactly three nonempty convex polyiamonds, meaning convex unions of unit lattice triangles. Their interiors are pairwise disjoint, their union is the hexagon, and no two pieces are related by a Euclidean plane isometry, including reflections. With one unit of area per unit triangle, the defect is the spread of the three areas, where $\operatorname{spread}(a,b,c)=\max\{a,b,c\}-\min\{a,b,c\}$.
    
    The auxiliary term $\mathrm{I}_n(x,y)$ is the spread for two full chords of lengths $x$ and $y$ cutting off pieces with $x-n$ and $y-n$ strips. The term $\mathrm{II}_n(x)$ is the least spread in a T-partition with first chord of length $x$ and second cut ending on that chord, ignoring congruence in this auxiliary minimization. For $n<x<2n$, let $\rho=\min_{j\in\mathbb Z}|x-n-4j|$. Lemma 6.4 gives the second formula below.
    $$
    \begin{aligned}
    \mathrm{I}_n(x,y)&=\operatorname{spread}\bigl(x^2-n^2,\,y^2-n^2,\,8n^2-x^2-y^2\bigr),\\
    \mathrm{II}_n(x)&=\max\left\{L,\frac{3|x^2-3n^2|+L}{2}\right\},
    \qquad L=(3n-x)\rho.
    \end{aligned}
    $$
    
    For $n=2,3$, one has $x_+=2n$. The convention immediately preceding Conjecture 6.3 omits both terms involving $x_+$.

## Source attribution

Authors: Érika Roldán

Location: §6, p. 24, Conjecture 6.3 and the convention in the preceding paragraph.

Érika Roldán posed Conjecture 6.3 and proved the two-parallel-chord construction (Proposition 5.3), the closed formula for the auxiliary T-partition minimum (Lemma 6.4), and exact values on Pell families (Propositions 6.2 and 6.5). The fixed TrureTuring declaration roldan_three_piece_defect_minimum supplies the attained minimum for every admissible side length.

Previous manuscript commit: `b6b54067f4b12c245d8f8702e8c65c005d7a8954`

## 中文题面

对每个整数 $n\ge 2$，记 $D_3(n)$ 为三角格中边长为 $n$ 的正六边形在所有合法剖分中的最小亏量。令 $x_-=\lfloor n\sqrt{3}\rfloor$，$x_+=x_-+1$。证明罗尔丹猜想
$$
D_3(n)=
\begin{cases}
\mathrm{II}_n(x_-), & n=2,3,\\
\min\bigl\{\mathrm{II}_n(x_-),\,\mathrm{II}_n(x_+),\,\mathrm{I}_n(x_-,x_+)\bigr\}, & n\ge 4.
\end{cases}
$$
对每个这样的 $n$，须证明等号右侧是所有合法剖分的亏量下界，并构造达到该下界的合法剖分。
