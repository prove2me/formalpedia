-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_symb0_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:40:51.381937+00:00
-- url     : https://prove2.me/submissions/89703e58-e925-4fe5-bbf2-9fdc8b687065

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_4d.hex_0f.Thm_GroundTheory_Automorphic_Sobolev_norm_symb0
import Theorems.hex_08.hex_60.Thm_GroundTheory_Automorphic_Sobolev_exists_pos_le_norm_prinSymb
import Theorems.hex_d8.hex_d6.Thm_GroundTheory_Automorphic_Sobolev_norm_prinSymb_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) (c : ι → ℂ)
    (w : ι → Fin m → E) (hell : ∀ ξ : E, ξ ≠ 0 → prinSymb c w ξ ≠ 0) :
    ∃ cl Cu : ℝ, 0 < cl ∧ 0 ≤ Cu ∧ (∀ ξ, cl * ‖ξ‖ ^ m ≤ ‖symb0 c w ξ‖) ∧
      ∀ ξ, ‖symb0 c w ξ‖ ≤ Cu * ‖ξ‖ ^ m := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_pos_le_norm_prinSymb hm c w hell
  refine ⟨(2 * Real.pi) ^ m * c₀, (2 * Real.pi) ^ m * ∑ i, ‖c i‖ * ∏ j, ‖w i j‖, by positivity,
    by positivity, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [norm_symb0, mul_assoc]; gcongr; exact hlow ξ
  · rw [norm_symb0, mul_assoc]; gcongr; exact norm_prinSymb_le c w ξ
end GroundTheory.Automorphic.Sobolev
