-- Prove2me | solution 1 for ReputationExit.ic_margin_robust
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:31:16.822824+00:00
-- url     : https://prove2.me/submissions/16a91cc2-8e0b-4710-a0d9-fbb055235cdf

import Mathlib.Tactic

set_option autoImplicit false

namespace ReputationExit

/-- **The incentive margin survives the approximation `V_*(η) ≈ V_*`** (proof of Theorem 1,
pp. 30–31). (1) If `f(a,c*)[v(a,c*) + V_*] ≥ f(a,0)[v(a,0) + \bar V_0] + ε` with `ε > 0`,
`|V_* - V_*(η)| < ε` and `0 ≤ f(a,c*) ≤ 1 - ξ` with `ξ > 0`, then
`f(a,c*)[v(a,c*) + V_*(η)] ≥ f(a,0)[v(a,0) + \bar V_0] + ξ ε > f(a,0)[v(a,0) + \bar V_0]`.
(2) The indifference condition for mixing fails: if the value of playing `0` is at most
`f(a,0)[v(a,0)+V_0] + ε₁`, the value of playing `c*` is at least `f(a,c*)[v(a,c*)+V_*(η)]`, and
the incentive constraint `f(a,0)[v(a,0)+V_0] < f(a,c*)[v(a,c*)+V_*(η)]` holds with slack larger
than `ε₁`, then the two values cannot be equal. -/
theorem ic_margin_robust_main :
    (∀ {f v V Vη g ε ξ : ℝ}, 0 ≤ f → f ≤ 1 - ξ → 0 < ξ → 0 < ε → |V - Vη| < ε →
      g + ε ≤ f * (v + V) → g + ξ * ε ≤ f * (v + Vη) ∧ g < f * (v + Vη)) ∧
    (∀ {W0 Wc B0 D ε₁ : ℝ}, W0 ≤ B0 + ε₁ → D ≤ Wc → ε₁ < D - B0 → W0 < Wc) := by
  constructor
  · intro f v V Vη g ε ξ hf0 hf hξ hε hV hIC
    have h1 : V - Vη ≤ ε := le_of_lt (lt_of_le_of_lt (le_abs_self _) hV)
    have h2 : f * (V - Vη) ≤ f * ε := mul_le_mul_of_nonneg_left h1 hf0
    have h3 : f * ε ≤ (1 - ξ) * ε := mul_le_mul_of_nonneg_right hf hε.le
    have e : f * (v + Vη) = f * (v + V) - f * (V - Vη) := by ring
    have h4 : 0 < ξ * ε := mul_pos hξ hε
    constructor <;> nlinarith
  · intro W0 Wc B0 D ε₁ h0 hc hs
    linarith

end ReputationExit

theorem solution :
    (∀ {f v V Vη g ε ξ : ℝ}, 0 ≤ f → f ≤ 1 - ξ → 0 < ξ → 0 < ε → |V - Vη| < ε →
      g + ε ≤ f * (v + V) → g + ξ * ε ≤ f * (v + Vη) ∧ g < f * (v + Vη)) ∧
    (∀ {W0 Wc B0 D ε₁ : ℝ}, W0 ≤ B0 + ε₁ → D ≤ Wc → ε₁ < D - B0 → W0 < Wc) :=
  ReputationExit.ic_margin_robust_main
