-- Prove2me | solution 1 for GlobalTheory.CellDens.Deriv.chart_deriv_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:46.162154+00:00
-- url     : https://prove2.me/submissions/ff00c0c2-6045-4627-b994-106d15294aff

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma
import Theorems.hex_86.hex_b5.Thm_GlobalTheory_CellDens_Deriv_bigCell_eq
import Theorems.hex_2b.hex_63.Thm_GlobalTheory_CellDens_Deriv_wC_mul_wC
import Theorems.hex_b9.hex_bb.Thm_GlobalTheory_CellDens_Deriv_dg_one
import Theorems.hex_7d.hex_09.Thm_GlobalTheory_CellDens_Deriv_um_zero
import Theorems.hex_24.hex_a5.Thm_GlobalTheory_CellDens_Deriv_exp_um_deriv
import Theorems.hex_5b.hex_c0.Thm_GlobalTheory_CellDens_Deriv_diag_deriv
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.CellDens.Deriv
theorem _root_.solution (k r : ℕ) :
    ∃ D : EE k r →L[ℝ] Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ,
      HasStrictFDerivAt (chart k r) D 0 ∧ ∀ v, D v = dchart k r v := by
  obtain ⟨D, hD, hD'⟩ := diag_deriv k r
  let P : EE k r →L[ℝ] (Fin r → ℂ) := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have h2 : HasStrictFDerivAt (fun v : EE k r => Matrix.diagonal (dg k r (fun a => 1 + v.2.1 a)))
      (D.comp P) 0 :=
    HasStrictFDerivAt.comp (0 : EE k r) (f := P) (by rw [map_zero]; exact hD) P.hasStrictFDerivAt
  have h1 := exp_um_deriv (E := EE k r)
    (-((umL (Nset k r)).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _))))
  have h3 := exp_um_deriv (E := EE k r)
    ((umL (Formalism.FourierDecayAlt.B2.UWb k r)).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)))
  have h4 := exp_um_deriv (E := EE k r)
    ((umL (Nset k r)).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have h := (((h1.mul' (h2.const_mul (wC k r))).mul' h3).mul' h4).const_mul (wC k r)
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_), fun v => ?_⟩
  · simp only [chart, bigCell_eq]
    rfl
  · have e : dg k r (fun _ => 1) = fun _ => 1 := by simpa using dg_one k r
    simp [e, P, dchart, umL, um_zero]
    change wC k r * (wC k r * um v.1.2) + (wC k r * (wC k r * um v.2.2) +
      (wC k r * (wC k r * D v.2.1) + wC k r * (-um v.1.1 * wC k r))) = _
    simp only [hD', ← mul_assoc, wC_mul_wC, one_mul, mul_neg, neg_mul]
    abel
end GlobalTheory.CellDens.Deriv
