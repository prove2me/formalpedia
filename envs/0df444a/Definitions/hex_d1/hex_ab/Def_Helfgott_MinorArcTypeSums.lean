-- Prove2me | Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
-- name    : Helfgott_MinorArcTypeSums
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T04:46:45.110259+00:00
-- url     : https://prove2.me/theorems/d1abf08e-1614-551c-b2d8-67741d601ec9
-- title:
--   [H, Ch. 4] Type I / Type II sums $S_I$, $S_I(\log)$, $S_{I'}$, $S_{II}$ for the minor arcs
-- statement:
--   ## [H, Ch. 4] the minor-arc Type I / Type II sums
--
--   The four finite sums that the minor-arc argument of [H] splits $S_{\eta_2}$ into (Vaughan's identity with $u=1$, $v=2$). With $\alpha$ an element of $\mathbb R/\mathbb Z$ (so $e(\alpha n)$ is `fourier n α`), $x>0$ and $\eta_2$ the book's smoothing:
--
--   - $S_I(\alpha;x,D)=\sum_{m\le D,\ m\text{ odd}}\mu(m)\sum_{n\text{ odd}} e(\alpha mn)\,\eta_2(mn/x)$ — [H, (4.29)];
--   - $S_{I,\log}(\alpha;x,D)=\sum_{m\le D,\ m\text{ odd}}\mu(m)\sum_{n\text{ odd}}\log n\, e(\alpha mn)\,\eta_2(mn/x)$ — [H, (4.39)];
--   - $S_{I'}(\alpha;x,U,V)=\sum_{v\le V,\ v\text{ odd}}\Lambda(v)\sum_{u\le U,\ u\text{ odd}}\mu(u)\sum_{n\text{ odd}} e(\alpha vun)\,\eta_2(vun/x)$ — [H, (4.49)];
--   - $S_{II}(\alpha;x,U,V)=\sum_{m\text{ odd}}\big(\sum_{d\mid m,\ d>U}\mu(d)\big)\sum_{n>V,\ n\text{ odd}}\Lambda(n)e(\alpha mn)\,\eta_2(mn/x)$ — [H, (3.9), (5.1)] with $v=2$.
--
--   The sums are realised platform-style: the additive character enters through `expSum`, using $(m)\cdot\alpha$ and $(vu)\cdot\alpha$ for the scaled frequencies, so that no real-valued `e` is needed. These are exactly the four objects bounded in [H, Ch. 4] and used in [H, §6.2–6.3]; the `Odd`/`Even` parity filters of [H, (3.9)] are kept verbatim.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/TypeI.lean` (`typeI`, `typeILog`, `typeI2`) and `MinorArcs/Decomposition.lean` (`typeII`); [H] (arXiv:1501.05438v2) eqs. (3.9), (4.29), (4.39), (4.49), (5.1).
-- source:
--   calr3/ternary-goldbach MinorArcs/TypeI.lean + MinorArcs/Decomposition.lean; Helfgott, Ternary Goldbach Problem, eqs (3.9),(4.29),(4.39),(4.49),(5.1)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting

open Classical
open scoped BigOperators ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Helfgott

/-- [H, (4.29)]: `∑_{m ≤ D odd} μ(m) ∑_{n odd} e(αmn) η₂(mn/x)`, on the circle. -/
noncomputable def typeI (α : AddCircle (1 : ℝ)) (x D : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊D⌋₊,
    (if Odd m then
      ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
        expSum (fun n => if Odd n then (((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
          ((m : ℕ) • α)
    else 0)

/-- [H, (4.39)]: `∑_{m ≤ D odd} μ(m) ∑_{n odd} (log n) e(αmn) η₂(mn/x)`. -/
noncomputable def typeILog (α : AddCircle (1 : ℝ)) (x D : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊D⌋₊,
    (if Odd m then
      ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
        expSum (fun n => if Odd n then
          ((Real.log (n : ℝ) : ℂ) * (((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℝ) : ℂ)) else 0)
          ((m : ℕ) • α)
    else 0)

/-- [H, (4.49)]: `∑_{v ≤ V odd} Λ(v) ∑_{u ≤ U odd} μ(u) ∑_{n odd} e(αvun) η₂(vun/x)`. -/
noncomputable def typeI2 (α : AddCircle (1 : ℝ)) (x U V : ℝ) : ℂ :=
  ∑ v ∈ Finset.Icc 1 ⌊V⌋₊,
    (if Odd v then
      ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) *
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
          (if Odd u then
            ((ArithmeticFunction.moebius u : ℝ) : ℂ) *
              expSum (fun n => if Odd n then
                (((etaTwo ((((v * u) * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
                ((v * u) • α)
          else 0)
    else 0)

/-- [H, (3.9), (5.1)] with `v = 2`:
`∑_{m odd} (∑_{d > U, d | m} μ(d)) ∑_{n > V odd} Λ(n) e(αmn) η₂(mn/x)`. -/
noncomputable def typeII (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
    (if Odd m then
      (∑ d ∈ m.divisors.filter (U < ·), ((ArithmeticFunction.moebius d : ℝ) : ℂ)) *
        expSum (fun n => if Odd n ∧ V < n then
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
          ((m : ℕ) • α)
    else 0)

end Helfgott


