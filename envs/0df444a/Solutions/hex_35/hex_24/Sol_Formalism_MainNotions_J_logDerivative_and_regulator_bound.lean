-- Prove2me | solution 1 for Formalism.MainNotions.J.logDerivative_and_regulator_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:15.300328+00:00
-- url     : https://prove2.me/submissions/1b52d74f-8a8d-4a09-96b7-ee5d65bcd164

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_50.hex_80.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_chiK_ne_one
import Theorems.hex_76.hex_74.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_chiK_real
import Theorems.hex_7a.hex_f2.Thm_Formalism_MainNotions_GlobalTheoryTheory_log_deriv_L_one_real_im_eq_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (hdl : |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps)
    (hrd : 1 ≤ D.host.rdE) (hx : 16 ≤ L.sc.x) :
    LocalQuadraticParts.adm23 L := by
  have : NeZero D.host.d := ⟨D.host.hyp.2.1.ne_zero⟩
  have : Fact D.host.d.Prime := ⟨D.host.hyp.2.1⟩
  refine ⟨⟨chiK D, ?_, ?_⟩, ?_⟩
  · intro n
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simp [chiK, MulChar.ringHomComp_apply, legendreSym]
  · have him := GlobalTheoryTheory.log_deriv_L_one_real_im_eq_zero (chiK D) (GlobalTheoryTheory.jnt_chiK_ne_one D) (GlobalTheoryTheory.jnt_chiK_real D)
    rw [L.logDerivative_at_one_eq]
    apply Complex.ext
    · simp [dlogL]
    · simpa [GlobalTheoryTheory.logDerivativeAtOne] using him.symm
  · have hx0 : 0 < L.sc.x := by linarith
    have hv : D.host.v = D.host.rdE / 2 := rfl
    have hrd0 : 0 < D.host.rdE := by linarith
    have hlrd : 0 ≤ Real.log D.host.rdE := Real.log_nonneg hrd
    have h1 : Real.log (Real.pi / D.host.v) = Real.log (2 * Real.pi) - Real.log D.host.rdE := by
      rw [hv, ← Real.log_div (by positivity) hrd0.ne']
      congr 1
      field_simp
    have h2 : Real.log (2 * Real.pi) ≤ 3 * Real.log 2 := by
      have : Real.log (2 * Real.pi) ≤ Real.log ((2 : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four])
      rwa [Real.log_pow] at this
    have h2' : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    have h3 : 4 * Real.log 2 ≤ Real.log L.sc.x := by
      have : Real.log ((2 : ℝ) ^ 4) ≤ Real.log L.sc.x := Real.log_le_log (by positivity) (by linarith)
      rwa [Real.log_pow] at this
    have h4 : L.La = Real.log L.sc.x + L.sc.L + Real.log D.host.rdE := by
      unfold SizeData₂.La Scale.a Scale.b
      rw [Real.log_mul (by positivity) hrd0.ne', Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h5 : |L.logDerivativeAtOne| ≤ L.sc.L := hdl
    have hg := Real.eulerMascheroniConstant_lt_two_thirds
    have hg0 : 0 < Real.eulerMascheroniConstant := by
      have := Real.one_half_lt_eulerMascheroniConstant; linarith
    have hl2 := Real.log_two_gt_d9
    obtain ⟨h5a, h5b⟩ := abs_le.mp h5
    unfold SizeData₂.logOm
    rw [h1, h4, abs_le]
    constructor <;> linarith
end Formalism.MainNotions.J
