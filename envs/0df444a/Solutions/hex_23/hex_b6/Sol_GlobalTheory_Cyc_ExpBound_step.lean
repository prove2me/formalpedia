-- Prove2me | solution 1 for GlobalTheory.Cyc.ExpBound.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:25.038654+00:00
-- url     : https://prove2.me/submissions/9ffbca57-7586-4c3d-a42e-c1e239fe7dd8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundary
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDualExponentialLeOfAinfValued
import Theorems.hex_28.hex_d5.Thm_GlobalTheory_Cyc_ExpBound_norm_le_of_twist
import Theorems.hex_fb.hex_51.Thm_GlobalTheory_Cyc_ExpBound_q_mem
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_Cyc_ExpBound_theta_q
import Theorems.hex_ee.hex_14.Thm_GlobalTheory_Cyc_ExpBound_theta_sub
import Theorems.hex_c8.hex_50.Thm_GlobalTheory_Cyc_ExpBound_pow_mem_bottomFiltration_zero
import Theorems.hex_bf.hex_68.Thm_P2M_GlobalTheory_Cyc_ExpBound_theta_pow__072fea97f8eb
import Theorems.hex_f7.hex_43.Thm_GlobalTheory_Cyc_ExpBound_act_mem
import Theorems.hex_2e.hex_14.Thm_P2M_GlobalTheory_Cyc_ExpBound_fil_mono__24372a600609
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_Cyc_ExpBound_theta_onto
import Theorems.hex_ee.hex_ed.Thm_GlobalTheory_Cyc_ExpBound_graded
import Theorems.hex_dd.hex_05.Thm_GlobalTheory_Cyc_ExpBound_twistedCoboundary_t_pow_mul
import Theorems.hex_b5.hex_66.Thm_P2M_GlobalTheory_Cyc_ExpBound_cob___498ccbd638f5
import Theorems.hex_ed.hex_21.Thm_GlobalTheory_Cyc_ExpBound_act_zeta
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b1.hex_77.Thm_GlobalTheory_BdRQuot_exists_t_eq
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_BdRQuot_exists_t_pow
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_BdRQuot_mem_Fil_iff
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_BdRQuot_mul_mem_zero
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill GlobalTheory.BdRQuot
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ExpBound
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
namespace GlobalTheory.Cyc.ExpBound
theorem _root_.solution (T : LocTied l P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s) {e i : ℕ} (hi : i < e)
    (R : GQ l → P.R.BdR) (hR : ∀ σ, R σ ∈ (P.PD (botExt l)).Fil (e : ℤ))
    (h : IntMod AI (Gj K s) e i R) :
    IntMod AI (Gj K s) e (i + 1)
      (fun σ => (l : P.R.BdR) ^ (1 + s + padicValInt l ((i : ℤ) - e)) * R σ) := by
  set J := GlobalTheory.ThetaTie.thetaL T
  set n := 1 + s + padicValInt l ((i : ℤ) - e) with hn
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨y, hy, rfl⟩ := exists_t_pow J 0 i b (by rwa [zero_add])
  have hl : (l : P.R.BdR) ^ n = P.ιB (AI.ιA ((l : Ainf l) ^ n)) := by simp
  have hl0 : (l : P.R.BdR) ^ n ∈ (P.PD (botExt l)).Fil 0 := hl ▸ AI.ainf_image_mem_filtration_zero _ _
  have hlθ : J.θ ((l : P.R.BdR) ^ n) = (l : PadicComplex l) ^ n := by
    have := theta_q J ((l : ℚ_[l]) ^ n)
    simpa using this
  have key := norm_le_of_twist (act := AI.actC) ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K hs
    (j := (i : ℤ) - e) (by omega) ((((AI.ζ 1 : OC l) : PadicComplex l) - 1) ^ i * J.θ y)
    (fun σ hσ => by
      obtain ⟨a, ha⟩ := H σ hσ
      have h1 := sub_mem (fil_mono' (show (i : ℤ) + 1 ≤ e + 1 by omega) ha)
        (fil_mono' (show (i : ℤ) + 1 ≤ e by omega) (hR σ))
      have hm := mul_mem_zero (q_mem ((P.χQ σ ^ ((i : ℤ) - e) : ℚ_[l]ˣ) : ℚ_[l])) (act_mem σ hy)
      have h2 := graded T J i (sub_mem hm hy) a (by
        rw [← twistedCoboundary_t_pow_mul]; convert h1 using 1; ring)
      rw [theta_sub J hm hy, J.θ_mul _ (q_mem _) _ (act_mem σ hy), theta_q, J.θ_act _ _ hy] at h2
      rw [map_mul, map_pow, map_sub, map_one, act_zeta K hs.1 hσ, chiC]
      convert h2 using 2
      ring)
  obtain ⟨a0, ha0⟩ := theta_onto T _ key
  obtain ⟨w, hw, ht, hθ⟩ := exists_t_eq T J
  refine ⟨(l : P.R.BdR) ^ n * (P.ιB P.tB ^ i * y) - P.ιB (AI.ιA (AI.ξ ^ i * a0)), ?_, fun σ hσ => ?_⟩
  · have hm := mul_mem_zero hl0 (mul_mem_zero (pow_mem_bottomFiltration_zero hw i) hy)
    have h1 := (J.θ_ker _ (sub_mem hm (AI.ainf_image_mem_filtration_zero _ a0))).1 (by
      rw [theta_sub J hm (AI.ainf_image_mem_filtration_zero _ a0), J.θ_mul _ hl0 _ (mul_mem_zero (pow_mem_bottomFiltration_zero hw i) hy),
        J.θ_mul _ (pow_mem_bottomFiltration_zero hw i) _ hy, theta_pow' J hw, hθ, hlθ, ha0, sub_self])
    have h2 := (P.PD (botExt l)).Fil_mul _ _ _ _ ((mem_Fil_iff T J i _).2 dvd_rfl) h1
    rw [Nat.cast_succ]
    convert h2 using 1
    rw [ht, map_mul, map_mul, map_pow, map_pow]
    ring
  · obtain ⟨a, ha⟩ := H σ hσ
    obtain ⟨a', ha'⟩ := cob_ι T e (AI.ξ ^ i * a0) σ
    refine ⟨(l : Ainf l) ^ n * a - a', ?_⟩
    convert mul_mem_zero hl0 ha using 1
    rw [map_sub, map_sub, ← ha', map_mul _ ((l : Ainf l) ^ n), map_mul P.ιB (AI.ιA _), ← hl]
    simp only [cob, map_sub, map_mul (P.actQdR σ) ((l : P.R.BdR) ^ n), map_pow, map_natCast]
    ring
end GlobalTheory.Cyc.ExpBound
