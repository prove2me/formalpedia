-- Prove2me | Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums
-- name    : Helfgott_MinorArcZeroSums
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T05:16:53.470534+00:00
-- url     : https://prove2.me/theorems/ac5ca057-540e-597c-956b-614cb34505a2
-- title:
--   The zero parts S_{0,∞}, S_{0,2} of the Vaughan decomposition (second choice)
-- statement:
--   Following [H, §3.4, (3.9) and (3.11)] with $f=1_{\text{odd}}$ ($v=2$), the two "zero" terms of Vaughan's identity are packaged for the circle $\mathbb{T}=\mathbb{R}/\mathbb{Z}$. Writing $\eta_2(t)=\eta(t)-\eta(t/2)$ for the minor-arc weight and $\Lambda$ for the von Mangoldt function, the summand is $\Lambda(n)e(\alpha n)\eta_2(n/x)$; then
--   $$S_{0,\infty}(\alpha,x,V)=\sum_{n\le V,\ n\text{ odd}}\Lambda(n)e(\alpha n)\eta_2(n/x),\qquad S_{0,2}(\alpha,x)=\sum_{n\le\lfloor x\rfloor,\ n\text{ even}}\Lambda(n)e(\alpha n)\eta_2(n/x).$$
--   These are the two terms that complete the decomposition $S_{\eta_2}=S_{I,1}-S_{I,2}+S_{II}+S_{0,\infty}+S_{0,2}$ of [H, (3.11)]; $S_{0,\infty}$ vanishes once $V\le x/4$, and $S_{0,2}$ is crudely $\le 3\log x$.
--
--   Formalization Note: $e(\alpha n)$ is represented by the additive character `fourier n α` on `AddCircle 1`, matching the convention of the sibling definition `Helfgott_MinorArcTypeSums`.
-- source:
--   Helfgott, The Ternary Goldbach Conjecture, MinorArcs/Decomposition.lean (S0inf, S0two)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums

open Classical
open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- [H, (3.11)]: the summand `Λ(n) e(αn) η₂(n/x)`, on the circle. -/
noncomputable def wt (α : AddCircle (1 : ℝ)) (x : ℝ) (n : ℕ) : ℂ :=
  fourier (n : ℤ) α * ((etaTwo ((n : ℝ) / x) : ℝ) : ℂ)

/-- `S_{0,∞} = ∑_{n ≤ V odd} Λ(n) e(αn) η₂(n/x)` [H, (3.9)] (with `f = 1_{odd}`). -/
noncomputable def S0inf (α : AddCircle (1 : ℝ)) (x : ℝ) (V : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 V,
    (if Odd n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * wt α x n else 0)

/-- `S_{0,2} = ∑_{n even} Λ(n) e(αn) η₂(n/x)` [H, (3.11)] (only powers of `2` contribute). -/
noncomputable def S0two (α : AddCircle (1 : ℝ)) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (if Odd n then 0 else ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * wt α x n)

end Helfgott


