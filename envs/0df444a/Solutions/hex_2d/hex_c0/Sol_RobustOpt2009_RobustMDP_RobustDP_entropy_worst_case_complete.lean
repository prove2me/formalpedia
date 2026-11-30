-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_worst_case_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:28.87176+00:00
-- url     : https://prove2.me/submissions/99f8220f-e2ed-4652-b81c-7b5097a686c0

import Mathlib
import Theorems.hex_82.hex_ee.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_saturation
import Theorems.hex_a6.hex_f4.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_tilt_divergence_limit
import Theorems.hex_4d.hex_54.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_worst_case_exists

open Filter RobustOpt2009.RobustMDP.RobustDP in
theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax : Fin n) (hmax : ∀ j, v j ≤ v jmax)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (-Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j) ≤ ρ →
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ}) (v jmax)) ∧
    (ρ < -Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j) →
      ∃ β, 0 ≤ β ∧ IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
        (∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) * v j)) := by
  refine ⟨fun h => entropy_saturation q hq hqpos v jmax hmax ρ h, fun h => ?_⟩
  have hlim := entropy_tilt_divergence_limit q hq hqpos v jmax hmax
  have hev := ((tendsto_order.1 hlim).1 ρ h).and (eventually_ge_atTop (0 : ℝ))
  obtain ⟨β₁, hgt, hβ₁⟩ := hev.exists
  obtain ⟨β, hβ, hgr⟩ := entropy_worst_case_exists q hq hqpos v ρ β₁ hρ hβ₁ hgt.le
  exact ⟨β, hβ.1, hgr⟩
