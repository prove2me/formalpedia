-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:55:33.488543+00:00
-- url     : https://prove2.me/submissions/37976be8-b30e-411e-a21b-16432c2d2869

import Theorems.hex_eb.hex_49.Thm_LowRandomnessDP_KNorm_Aux_random_covering_points
import Theorems.hex_0c.hex_34.Thm_LowRandomnessDP_KNorm_Aux_mssp_of_points

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 0 < d → ∀ K : Set (Vec d), IsBody K →
      euclideanBall d 1 ⊆ K → K ⊆ euclideanBall d (Real.sqrt d) →
      ∀ ρ : ℝ, 0 < ρ → ∃ (P : CellPartition d) (k : ℕ → ℕ),
        IsMSSP K P k ρ ∧ RateBound C d k ∧ P.cells.Countable := by
  obtain ⟨C, hC, h⟩ := Aux.random_covering_points
  refine ⟨C, hC, ?_⟩
  intro d hd K hK h1 h2 ρ hρ
  obtain ⟨S, k, hS, hcov, hk⟩ := h d hd K hK h1 h2
  obtain ⟨P, hP, hPc⟩ := Aux.mssp_of_points hd K hK S hS hcov k
    (fun ℓ h1 h2 => ⟨(hk ℓ h1 h2).1, (hk ℓ h1 h2).2.2⟩) ρ hρ
  exact ⟨P, k, hP, fun ℓ h1 h2 => (hk ℓ h1 h2).2.1, hPc⟩
