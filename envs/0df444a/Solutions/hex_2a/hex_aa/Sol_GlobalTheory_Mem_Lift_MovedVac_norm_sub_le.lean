-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.MovedVac.norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:45:39.543162+00:00
-- url     : https://prove2.me/submissions/ecd8aeb1-dce4-4b97-bd70-dc4333af7874

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtLineDH
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivEqQuadComm
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedVacuumDeriv
import Theorems.hex_93.hex_55.Thm_GlobalTheory_Mem_Lift_MovedVac_omL_apply
import Theorems.hex_ef.hex_ad.Thm_GlobalTheory_Mem_Lift_MovedVac_omL_self
import Theorems.hex_fb.hex_3d.Thm_GlobalTheory_Mem_Lift_MovedVac_abs_omJ_le
import Theorems.hex_0f.hex_39.Thm_P2M_GlobalTheory_Mem_Lift_MovedVac_calc__f9f333282ade

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.MovedVac
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B}
set_option linter.unusedSectionVars false
namespace GlobalTheory.Mem.Lift.MovedVac
theorem _root_.solution (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) {f : B} (hf : Sm ρ f) (u z : V) :
    ‖ρ (u + z) f - ρ u f‖ ≤ ‖dH ρ z f‖ + π * (‖u‖ * ‖z‖) * ‖f‖ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ρ (u + s • z) f) (fderiv ℝ (fun u => ρ u f) (u + s • z) z) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => u + s • z) z s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_add u
    exact (ContDiff.differentiable hf (by simp) _).hasFDerivAt.comp_hasDerivAt s h2
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => ρ (u + s • z) f)
    (C := ‖dH ρ z f‖ + π * (‖u‖ * ‖z‖) * ‖f‖) (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => ?_)
  · simpa using this
  · have e : omJ J (u + s • z) z = omJ J u z := by
      rw [← omL_apply, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        omL_self hJ, smul_zero, add_zero, omL_apply]
    rw [(calc' hJ h hf).2.2.1, e]
    refine (_root_.norm_sub_le _ _).trans ?_
    rw [h.2.2.1, norm_smul, h.2.2.1]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have := abs_omJ_le (J := J) u z
    gcongr
end GlobalTheory.Mem.Lift.MovedVac
