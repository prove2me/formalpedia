-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TheoremHSM_proof_4683d929104f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:41:57.982872+00:00
-- url     : https://prove2.me/submissions/7e85005a-1939-4bda-967c-f2af309a6c73

import Mathlib
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_cb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTheoremHSM
import Theorems.hex_0f.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_resolutionVolumeL2_le_sqrt_two_mul_f2b620f9ada1
import Theorems.hex_b1.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_toInt_c4ce1953d37e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TheoremHSM
theorem _root_.solution (h₁ : ReductionToProjective.Statement) (h₂ : HilbertSamuelProjective.Statement)
    (h₃ : ResolutionSupBound.Statement) : TheoremHSM.Statement := by
  intro D Ω _ _ κ _ I d hI
  refine ⟨?_, ?_⟩
  · have hA := (h₁ D Ω κ I d hI).2
    have hB := (h₂ D I hI).const_mul_left (genDeg (ι := GlobalTheory κ) (coordIdeal ℤ d.x) D 1 : ℝ)
    exact (hA.add hB).congr_left fun n => by ring
  · obtain ⟨C, hC⟩ := ResolutionSupBound.toInt h₃ D Ω κ d
    refine ⟨max C 0 * Real.sqrt 2, fun n hn f hf z hz => ?_⟩
    have hp : 0 ≤ (n : ℝ) ^ ((D : ℝ) / 2) := by positivity
    have hv : 0 ≤ resolutionVolumeL2 d n f := Real.sqrt_nonneg _
    calc ptNorm d.m (Int.castRingHom ℂ) n f z ≤ C * (n : ℝ) ^ ((D : ℝ) / 2) * resolutionVolumeL2 d n f :=
          hC n hn f hf z hz
      _ ≤ max C 0 * (n : ℝ) ^ ((D : ℝ) / 2) * resolutionVolumeL2 d n f :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) hv
      _ ≤ max C 0 * (n : ℝ) ^ ((D : ℝ) / 2) * (Real.sqrt 2 * resolutionSectionL2Norm d n f) :=
          mul_le_mul_of_nonneg_left (resolutionVolumeL2_le_sqrt_two_mul d n f)
            (mul_nonneg (le_max_right _ _) hp)
      _ = max C 0 * Real.sqrt 2 * (n : ℝ) ^ ((D : ℝ) / 2) * resolutionSectionL2Norm d n f := by ring
end TheoremHSM
end GroundTheory.Heights₂.Heights.HilbertSamuel
