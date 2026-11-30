-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.jacGauge_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:13.225667+00:00
-- url     : https://prove2.me/submissions/01b4faaf-90f5-45d9-aac9-686eb79eecf2

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_8d.hex_3c.Thm_Formalism_L2_SG_Pf_Jac_rhs_eq
import Theorems.hex_81.hex_1b.Thm_Formalism_L2_SG_Pf_Jac_cWeight_nonneg
import Theorems.hex_66.hex_c4.Thm_Formalism_L2_SG_Pf_Jac_zWeight_nonneg
import Theorems.hex_8a.hex_47.Thm_Formalism_L2_SG_Pf_Jac_const_eq
import Theorems.hex_c8.hex_e1.Thm_Formalism_L2_SG_Pf_Jac_jacConst_nonneg
import Theorems.hex_81.hex_02.Thm_Formalism_L2_SG_Pf_Jac_aemeas_F
import Theorems.hex_33.hex_90.Thm_Formalism_L2_SG_Pf_Jac_lhs_c
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_32.hex_a6.Thm_Formalism_FourierDecayAlt_P_weight_factorization
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Jac
theorem _root_.solution (hB : BruhatHaar) (hW : WbHaar) (hE : GaugeExists) : JacGauge := by
  intro k r z z' hk hz hz' hT hT' μ μW μW' hμ hμW hμW' a a' ha ha' hma hma' κ hκ μsec hsec φ hφ
  obtain ⟨μb, hμb⟩ := (hE k r).2
  have : SigmaFinite μW := hμW.1
  have : SigmaFinite μW' := hμW'.1
  set T := Tz k r z with hTdef
  set T' := Tz k r z' with hT'def

  have hR : ∀ q : (Fin r → ℂ) × ℂ, ∫⁻ s, ∫⁻ s', φ (fun i j => (Matrix.of s * bigCell k r q.1 (μsec q.2) *
      (Matrix.of s')⁻¹) i j) ∂(Formalism.MainNotions.S.muS μW' (Formalism.MainNotions.S.haarLie (Nset k r) (ENNReal.ofReal κ)))
      ∂(Formalism.MainNotions.S.muS μW (Formalism.MainNotions.S.haarLie (Nset k r) (ENNReal.ofReal κ))) =
      ENNReal.ofReal κ * ENNReal.ofReal κ * Jint φ μW μW' (bigCell k r q.1 (μsec q.2)) :=
    fun q => rhs_eq hφ μW μW' ENNReal.ofReal_ne_top _
  simp_rw [hR]
  rw [Measure.volume_eq_prod, lintegral_prod _ (aemeas_F hφ μW μW' hT hT' hsec _)]

  rw [hB k r μ μb hμ hμb φ hφ]
  simp_rw [lhs_c hφ hW hk hz hz' hT hT' hμb hμW hμW' ha ha' hma hma' hsec]

  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun c => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ζ => ?_
  have hcw := cWeight_nonneg (k := k) c
  have hzw := zWeight_nonneg (k := k) T T' ζ
  have hwf : bcWeight k r T T' (c, ζ) = Formalism.FourierDecayAlt.B2.cWeight k r c * Formalism.FourierDecayAlt.B2.zWeight k T T' ζ :=
    Formalism.FourierDecayAlt.P.weight_factorization k r T T' (c, ζ)
  have key : ENNReal.ofReal (2 ^ r) * ENNReal.ofReal (wbConst k T T' a a') =
      ENNReal.ofReal (jacConst k r T T' a a' κ) * (ENNReal.ofReal κ * ENNReal.ofReal κ) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ.le,
      ← ENNReal.ofReal_mul (jacConst_nonneg hT hT' ha ha' hκ), const_eq hT hT' ha ha' hκ]
  rw [hwf, ENNReal.ofReal_mul hcw]
  simp only [← hTdef, ← hT'def]
  symm
  calc ENNReal.ofReal (jacConst k r T T' a a' κ) * (ENNReal.ofReal (Formalism.FourierDecayAlt.B2.cWeight k r c) *
          ENNReal.ofReal (Formalism.FourierDecayAlt.B2.zWeight k T T' ζ) *
          (ENNReal.ofReal κ * ENNReal.ofReal κ * Jint φ μW μW' (bigCell k r c (μsec ζ))))
      = (ENNReal.ofReal (jacConst k r T T' a a' κ) * (ENNReal.ofReal κ * ENNReal.ofReal κ)) *
          (ENNReal.ofReal (Formalism.FourierDecayAlt.B2.cWeight k r c) *
          (ENNReal.ofReal (Formalism.FourierDecayAlt.B2.zWeight k T T' ζ) * Jint φ μW μW' (bigCell k r c (μsec ζ)))) := by ring
    _ = (ENNReal.ofReal (2 ^ r) * ENNReal.ofReal (wbConst k T T' a a')) *
          (ENNReal.ofReal (Formalism.FourierDecayAlt.B2.cWeight k r c) *
          (ENNReal.ofReal (Formalism.FourierDecayAlt.B2.zWeight k T T' ζ) * Jint φ μW μW' (bigCell k r c (μsec ζ)))) := by rw [key]
    _ = _ := by ring
end Formalism.L2.SG.Pf.Jac
