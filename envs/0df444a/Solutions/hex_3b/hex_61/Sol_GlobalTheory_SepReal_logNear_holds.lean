-- Prove2me | solution 1 for GlobalTheory.SepReal.logNear_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:37.553323+00:00
-- url     : https://prove2.me/submissions/8ee70768-16f4-4214-83a2-2f580d00f2ac

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
import Theorems.hex_be.hex_01.Thm_P2M_GlobalTheory_MatLog_norm_logS_le__df254333a3bf
import Theorems.hex_ad.hex_a8.Thm_GlobalTheory_MatLog_exp_logS_comm
import Theorems.hex_73.hex_cb.Thm_GlobalTheory_MatLog_logS_inv
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_MatLog_map_logS
import Theorems.hex_29.hex_34.Thm_GlobalTheory_SepReal_LogNearPf_hsn_J_conj
import Theorems.hex_08.hex_a7.Thm_GlobalTheory_SepReal_LogNearPf_hsn_eq_norm
import Theorems.hex_c9.hex_64.Thm_GlobalTheory_SepReal_LogNearPf_logS_J_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal
open NormedSpace GlobalTheory.MatLog GlobalTheory.SepReal.LogNearPf
open scoped Matrix.Norms.Frobenius
namespace GlobalTheory.SepReal
theorem _root_.solution : LogNear := by
  intro m ε δ hδ g hg hgd
  have hJJ : Jm ε * Jm ε = 1 := Formalism.REAL.Jm_mul_self ε
  have hgu : gᴴ * Jm ε * g = Jm ε := hg
  have hleft : Jm ε * gᴴ * Jm ε * g = 1 := by
    calc Jm ε * gᴴ * Jm ε * g = Jm ε * (gᴴ * Jm ε * g) := by noncomm_ring
      _ = 1 := by rw [hgu, hJJ]
  have hginv : g⁻¹ = Jm ε * gᴴ * Jm ε := Matrix.inv_eq_left_inv hleft
  set Y : Mat m := g - 1 with hYdef
  have hgY : g = 1 + Y := by rw [hYdef]; abel
  have hYn : ‖Y‖ ≤ δ := by rw [← hsn_eq_norm]; exact hgd
  have hY4 : ‖Y‖ ≤ 1 / 4 := hYn.trans hδ
  let S : Subalgebra ℂ (Mat m) := Algebra.elemental ℂ Y
  letI : NormedCommRing S := { SubringClass.toNormedRing S with mul_comm := mul_comm }
  letI : NormedAlgebra ℂ S := inferInstance
  haveI : CompleteSpace S := inferInstance
  let y : S := ⟨Y, Algebra.elemental.self_mem ℂ Y⟩
  have hy : ‖y‖ = ‖Y‖ := rfl
  have hy1 : ‖-y‖ < 1 := (norm_neg y).trans_lt (hy.trans_lt (by linarith))
  let u : Sˣ := Units.oneSub (-y) hy1
  let w : S := ↑u⁻¹
  have hu : (u : S) = 1 + y := by simp [u, Units.oneSub]
  have hw : w * (1 + y) = 1 := by rw [← hu]; exact u.inv_mul
  have hwg : (w : Mat m) * g = 1 := by
    have := congrArg Subtype.val hw
    rw [hgY]; simpa using this
  have hwv : (w : Mat m) = g⁻¹ := (Matrix.inv_eq_left_inv hwg).symm
  let y' : S := w - 1
  have hy'v : (y' : Mat m) = Jm ε * Yᴴ * Jm ε := by
    show (w : Mat m) - 1 = _
    rw [hwv, hginv, hYdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, mul_one, hJJ]
  have hy' : ‖y'‖ = ‖Y‖ := by
    show ‖(y' : Mat m)‖ = ‖Y‖
    rw [hy'v, ← hsn_eq_norm, ← hsn_eq_norm, hsn_J_conj]
  have hy4 : ‖y‖ ≤ 1 / 4 := by rw [hy]; exact hY4
  have hy'4 : ‖y'‖ ≤ 1 / 4 := by rw [hy']; exact hY4
  have e1 := exp_logS_comm y hy4
  have hneg : logS y' = -logS y := logS_inv y w hy4 hy'4 hw
  have hval : Continuous S.val := continuous_subtype_val
  have m1 : S.val (logS y) = logS Y := map_logS S.val hval (by linarith)
  have m2 : S.val (logS y') = logS (Jm ε * Yᴴ * Jm ε) := by
    rw [map_logS S.val hval (by linarith)]; exact congrArg logS hy'v
  refine ⟨logS Y, ?_, ?_, ?_⟩
  · show (logS Y)ᴴ * Jm ε + Jm ε * logS Y = 0
    have hc : Jm ε * (logS Y)ᴴ * Jm ε = -logS Y := by
      rw [logS_J_conj ε (by linarith), ← m2, hneg, map_neg, m1]
    calc (logS Y)ᴴ * Jm ε + Jm ε * logS Y = Jm ε * (Jm ε * (logS Y)ᴴ * Jm ε) + Jm ε * logS Y := by
          rw [← mul_assoc, ← mul_assoc, hJJ, one_mul]
      _ = 0 := by rw [hc, mul_neg, neg_add_cancel]
  · rw [hsn_eq_norm, ← m1]
    have := norm_logS_le' hy4
    show ‖logS y‖ ≤ 2 * δ
    rw [hy] at this; linarith [norm_nonneg Y]
  · have := map_exp_of_mem_ball (𝕂 := ℂ) S.val hval (logS y) ((expSeries_radius_eq_top ℂ S).symm ▸ edist_lt_top _ _)
    rw [m1] at this
    have h2 : S.val (1 + y) = 1 + Y := by rw [map_add, map_one]; rfl
    rw [hgY, ← h2]
    exact this.symm.trans (congrArg S.val e1)
end GlobalTheory.SepReal
