-- Prove2me | solution 1 for LeastSquares.sphere_bddAbove_with_sigma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:55.106506+00:00
-- url     : https://prove2.me/submissions/54d87fe0-5f71-466f-9b57-b34fb247b8e1

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_76.hex_fe.Thm_LeastSquares_empiricalSphere_subset_localizedBall

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {H : Set (X → ℝ)} {u σ : ℝ} {x : Fin n → X} (hσ : 0 < σ)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H u x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    ∀ w : Fin n → ℝ, BddAbove {y | ∃ g ∈ empiricalSphere n H u x,
        y = |σ / n * ∑ i, w i * g (x i)|} := by
  intro w
  have h_subset := empiricalSphere_subset_localizedBall H u x
  obtain ⟨M, hM⟩ := hbdd w
  use σ * M
  intro y hy
  obtain ⟨g, hg_sphere, hy_eq⟩ := hy
  rw [hy_eq]
  have hg_ball := h_subset hg_sphere
  have h_bound := hM ⟨g, hg_ball, rfl⟩
  -- |σ/n * ∑| = σ * |n⁻¹ * ∑| (since σ > 0)
  have h_eq : |σ / n * ∑ i, w i * g (x i)| = σ * |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
    rw [div_eq_mul_inv]
    -- σ * n⁻¹ * ∑ = σ * (n⁻¹ * ∑)
    rw [mul_assoc]
    rw [abs_mul, abs_of_pos hσ]
  rw [h_eq]
  exact mul_le_mul_of_nonneg_left h_bound (le_of_lt hσ)
end LeastSquares
