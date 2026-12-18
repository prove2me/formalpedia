-- Prove2me | Definitions.hex_5b.hex_0c.Def_ScreeningFrontiers_Reconstruction
-- name    : ScreeningFrontiers_Reconstruction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:48.269883+00:00
-- url     : https://prove2.me/theorems/5b0c0395-0837-59ff-a5a3-67d5d0716984
-- title:
--   The $(X^\star,x,p)$-reconstruction (§4.1)
-- statement:
--   For a finite frontier $X^\star=\{x_0=\emptyset,x_1,\dots,x_m\}$ in increasing surplus order and a deterministic mechanism $(x,p)$: $x^+(t)$ is the surplus-least element of $X^\star$ with $v(x^+,t)\ge v(x(t),t)$, $x^-(t)$ the surplus-greatest with $v(x^-,t)<v(x(t),t)$, $\alpha(t)=\frac{v(x(t),t)-v(x^-(t),t)}{v(x^+(t),t)-v(x^-(t),t)}$ ($\alpha=1$, $x^\pm=\emptyset$ if $x(t)=\emptyset$). The reconstruction assigns the lottery $\alpha(t)\delta_{x^+(t)}+(1-\alpha(t))\delta_{x^-(t)}$ and keeps the payment $p(t)$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 4.1, p. 23

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set

namespace ScreeningFrontiers

variable {X : Type*} {m : ℕ}

/-- The index of `x⁺(t) = inf {x' ∈ X⋆ : v(x',t) ≥ v(y,t)}` for the finite frontier
`X⋆ = {xs 0, …, xs m}` listed in increasing surplus order (arXiv:2602.20087v2, Section 4.1, p. 23):
the smallest index `i` with `v(xs i, t) ≥ v(y, t)`. (The default `m` is never used when `y` is
dominated in surplus by an element of `X⋆`.) -/
noncomputable def reconPlusIdx (v : X → ℝ → ℝ) (xs : Fin (m + 1) → X) (y : X) (t : ℝ) :
    Fin (m + 1) := by
  classical
  exact if h : (Finset.univ.filter fun i => v y t ≤ v (xs i) t).Nonempty then
    (Finset.univ.filter fun i => v y t ≤ v (xs i) t).min' h else Fin.last m

/-- The index of `x⁻(t) = sup {x' ∈ X⋆ : v(x',t) < v(y,t)}` (arXiv:2602.20087v2, p. 23): the
largest index `i` with `v(xs i, t) < v(y, t)`. (The default `0` is never used when `y ≠ ∅`.) -/
noncomputable def reconMinusIdx (v : X → ℝ → ℝ) (xs : Fin (m + 1) → X) (y : X) (t : ℝ) :
    Fin (m + 1) := by
  classical
  exact if h : (Finset.univ.filter fun i => v (xs i) t < v y t).Nonempty then
    (Finset.univ.filter fun i => v (xs i) t < v y t).max' h else 0

/-- The weight `α(t) = (v(x,t) − v(x⁻,t)) / (v(x⁺,t) − v(x⁻,t))` of `x⁺(t)`, and `α = 1` when the
allocation is the outside option `o` (arXiv:2602.20087v2, p. 23). -/
noncomputable def reconAlpha (v : X → ℝ → ℝ) (o : X) (xs : Fin (m + 1) → X) (y : X) (t : ℝ) :
    ℝ := by
  classical
  exact if y = o then 1 else
    (v y t - v (xs (reconMinusIdx v xs y t)) t) /
      (v (xs (reconPlusIdx v xs y t)) t - v (xs (reconMinusIdx v xs y t)) t)

/-- The reconstructed lottery: `α(t)·δ_{x⁺(t)} + (1 − α(t))·δ_{x⁻(t)}`, and `δ_o` when the
allocation is the outside option (then `x⁺ = x⁻ = ∅` by the paper's convention, p. 23). -/
noncomputable def reconLottery [MeasurableSpace X] (v : X → ℝ → ℝ) (o : X) (xs : Fin (m + 1) → X)
    (y : X) (t : ℝ) : Measure X := by
  classical
  exact if y = o then Measure.dirac o else
    ENNReal.ofReal (reconAlpha v o xs y t) • Measure.dirac (xs (reconPlusIdx v xs y t)) +
      ENNReal.ofReal (1 - reconAlpha v o xs y t) • Measure.dirac (xs (reconMinusIdx v xs y t))

/-- The `(X⋆, x, p)`-reconstruction (arXiv:2602.20087v2, Section 4.1, p. 23): the stochastic
mechanism that assigns to report `t` the lottery over `{x⁺(t), x⁻(t)}` with probability `α(t)` on
`x⁺(t)`, and keeps the payment `p(t)` unchanged. -/
noncomputable def reconstruction [MeasurableSpace X] (v : X → ℝ → ℝ) (o : X)
    (xs : Fin (m + 1) → X) (mech : Mech X) : Mech (Measure X) where
  alloc t := reconLottery v o xs (mech.alloc t) t
  pay := mech.pay

end ScreeningFrontiers


