-- Prove2me | Definitions.hex_51.hex_fa.Def_DynThreshRD_Cellini
-- name    : DynThreshRD_Cellini
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:36.987547+00:00
-- url     : https://prove2.me/theorems/51fa3893-a5b4-5c92-850d-3a0ab5443b20
-- title:
--   The parametric model (7) of Cellini et al. (2010)
-- statement:
--   The noise ε_t = Y_t - ∑_{m=0}^{t} θ_m A_{t-m} of (7), and the infinite-horizon parametric model: ∑_m γ^m |θ_m| < ∞, integrable discounted outcome sums from the cutoff, and conditional noise means at the cutoff not shifted by the time-t action.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Section 1.3, p. 5, eq. (7); Lemma D.1, pp. 61-62

import Definitions.hex_a1.hex_86.Def_DynThreshRD_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # The parametric model (7) of Cellini et al. (2010), arXiv:2512.15244v2, p. 5

`Y_t = ∑_{t' ≤ t} θ_{t-t'} A_{t'} + ε_t`, i.e. `ε_t := Y_t - ∑_{m=0}^{t} θ_m A_{t-m}`, with
homogeneous effects `θ_m` and noise whose conditional means at the cutoff carry no effect of the
time-`t` action. -/

/-- The noise `ε_t = Y_t - ∑_{m=0}^{t} θ_m A_{t-m}` of (7) on a trajectory. -/
def cellEps (θ : ℕ → ℝ) (ω : ℕ → Obs) (t : ℕ) : ℝ :=
  Yt ω t - ∑ m ∈ range (t + 1), θ m * At ω (t - m)

/-- The parametric model (7) with an infinite horizon, as used in the proof of Lemma D.1
(pp. 61-62): `∑_m γ^m |θ_m| < ∞`; the discounted outcome sums from the cutoff are integrable
(so the Q-functions are finite); and the time-`t` action does not shift the conditional mean of
the noise, `E[ε_{t+j} | S_t, Z_t = c, A_t = 1] = E[ε_{t+j} | S_t, Z_t = c, A_t = 0]` for all
`j ≥ 0` and a.e. history. -/
def CelliniModel (M : Model) (γ c : ℝ) (θ : ℕ → ℝ) : Prop :=
  Summable (fun m => γ ^ m * |θ m|) ∧
  ∀ t : ℕ, ∀ᵐ ω ∂(law M c),
    (∀ a : Bool, ∫⁻ ω', absRetFrom ⊤ γ .Y t ω' ∂(forcedLaw M c t (St ω t) (c : EReal) a) < ⊤) ∧
    ∀ j : ℕ, ∫ ω', cellEps θ ω' (t + j) ∂(forcedLaw M c t (St ω t) (c : EReal) true) =
      ∫ ω', cellEps θ ω' (t + j) ∂(forcedLaw M c t (St ω t) (c : EReal) false)

end DynThreshRD

end


