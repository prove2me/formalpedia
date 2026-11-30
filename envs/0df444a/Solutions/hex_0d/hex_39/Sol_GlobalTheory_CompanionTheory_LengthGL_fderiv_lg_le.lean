-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.fderiv_lg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:17.742044+00:00
-- url     : https://prove2.me/submissions/5c1bee3c-db39-45b8-ad0b-94fdef1bf637

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_01.hex_c5.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_eq
import Theorems.hex_8f.hex_41.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_mul_le
import Theorems.hex_38.hex_ad.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiff_hs
import Theorems.hex_6b.hex_5c.Thm_GlobalTheory_CompanionTheory_LengthGL_phi_pos
import Theorems.hex_34.hex_0c.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_le_two
import Theorems.hex_86.hex_57.Thm_GlobalTheory_CompanionTheory_LengthGL_differentiableAt_inv
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_CompanionTheory_LengthGL_fderiv_inv_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LengthGL
theorem _root_.solution {x : Mat n} (hx : x ∈ GLs n) {X : Mat n} (hX : hs X = 1) :
    |fderiv ℝ lg x (x * X)| ≤ 2 := by
  have hd : HasFDerivAt (fun y : Mat n => y⁻¹) (fderiv ℝ (fun y : Mat n => y⁻¹) x) x :=
    (differentiableAt_inv hx).hasFDerivAt
  have dh : ∀ y : Mat n, HasFDerivAt hs (fderiv ℝ hs y) y := fun y =>
    (contDiff_hs.differentiable (by simp) y).hasFDerivAt
  have hΦ : HasFDerivAt (fun y : Mat n => 1 + (hs y + hs y⁻¹))
      (fderiv ℝ hs x + (fderiv ℝ hs x⁻¹).comp (fderiv ℝ (fun y : Mat n => y⁻¹) x)) x :=
    ((dh x).add ((dh x⁻¹).comp x hd)).const_add 1
  have hl := hΦ.log (phi_pos x).ne'
  have hl2 := HasFDerivAt.congr_of_eventuallyEq (f₁ := (lg : Mat n → ℝ)) hl (Filter.Eventually.of_forall lg_eq)
  have hval : fderiv ℝ lg x (x * X) = (1 + (hs x + hs x⁻¹))⁻¹ * (fderiv ℝ hs x (x * X) +
      fderiv ℝ hs x⁻¹ (fderiv ℝ (fun y : Mat n => y⁻¹) x (x * X))) := by
    rw [hl2.fderiv]
    rfl
  rw [hval, fderiv_inv_mul hx X, map_neg]
  have hA : |fderiv ℝ hs x (x * X)| ≤ 2 * hs x :=
    hs_le_two _ _ (by simpa [hX] using hs_mul_le x X)
  have hB : |fderiv ℝ hs x⁻¹ (X * x⁻¹)| ≤ 2 * hs x⁻¹ :=
    hs_le_two _ _ (by simpa [hX] using hs_mul_le X x⁻¹)
  have hp := phi_pos x
  rw [abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
  have h6 := abs_add_le (fderiv ℝ hs x (x * X)) (-fderiv ℝ hs x⁻¹ (X * x⁻¹))
  rw [abs_neg] at h6
  linarith
end GlobalTheory.CompanionTheory.LengthGL
