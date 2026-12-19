-- Prove2me | solution 2 for GlobalTheory.Cyc.ExpBound.norm_le_of_intMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T06:43:39.307475+00:00
-- url     : https://prove2.me/submissions/c114daf8-90bb-441f-a822-63d3e9c14f94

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
import Theorems.hex_19.hex_60.Thm_GlobalTheory_Cyc_ExpBound_norm_le_of_log
import Theorems.hex_8c.hex_51.Thm_GlobalTheory_Cyc_ExpBound_sum_val
import Theorems.hex_ae.hex_d2.Thm_GlobalTheory_Cyc_ExpBound_om_mem
import Theorems.hex_fb.hex_51.Thm_GlobalTheory_Cyc_ExpBound_q_mem
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_Cyc_ExpBound_theta_q
import Theorems.hex_ee.hex_14.Thm_GlobalTheory_Cyc_ExpBound_theta_sub
import Theorems.hex_f7.hex_43.Thm_GlobalTheory_Cyc_ExpBound_act_mem
import Theorems.hex_34.hex_f5.Thm_GlobalTheory_Cyc_ExpBound_t_mem
import Theorems.hex_ee.hex_ed.Thm_GlobalTheory_Cyc_ExpBound_graded
import Theorems.hex_dd.hex_05.Thm_GlobalTheory_Cyc_ExpBound_twistedCoboundary_t_pow_mul
import Theorems.hex_2f.hex_60.Thm_GlobalTheory_Cyc_ExpBound_zeta_mem
import Theorems.hex_ed.hex_21.Thm_GlobalTheory_Cyc_ExpBound_act_zeta
import Theorems.hex_77.hex_19.Thm_GlobalTheory_Cyc_ExpBound_iterate
import Theorems.hex_79.hex_f5.Thm_GlobalTheory_Cyc_ExpBound_norm_zeta
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_BdRQuot_exists_t_pow
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_BdRQuot_mul_mem_zero
import Theorems.hex_ba.hex_d6.Thm_GlobalTheory_BdRQuot_pow_mem_Fil
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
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
theorem _root_.solution (T : LocTied l P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s) (e : ℕ)
    (α : Om l) (hα : α ∈ Ks K s)
    (H : IntMod AI (Gj K s) e 0 (fun σ => algebraMap ℚ_[l] P.R.BdR (logZl l (P.χQ σ : ℚ_[l])) *
      (algebraMap (Om l) P.R.BdR α * P.ιB P.tB ^ e))) :
    ‖α‖ ≤ (l : ℝ) ^ (((e * (s + 1) + padicValNat l e.factorial + 1 + s : ℕ) : ℝ) +
      (e : ℝ) / ((l : ℝ) - 1)) := by
  set J := GlobalTheory.ThetaTie.thetaL T
  have hG := iterate T K hs (e := e) (fun σ => algebraMap ℚ_[l] P.R.BdR (logZl l (P.χQ σ : ℚ_[l])) *
    (algebraMap (Om l) P.R.BdR α * P.ιB P.tB ^ e))
    (fun σ => mul_mem_zero (q_mem _) (mul_mem_zero (om_mem _)
      (by simpa using pow_mem_Fil (t_mem (P := P)) e)))
    H e le_rfl
  have hsum : ∑ k ∈ Finset.range e, (1 + s + padicValInt l ((k : ℤ) - e)) =
      e * (s + 1) + padicValNat l e.factorial := by
    rw [Finset.sum_add_distrib, sum_val, Finset.sum_const, Finset.card_range, smul_eq_mul,
      add_comm 1 s]
  rw [hsum] at hG
  generalize e * (s + 1) + padicValNat l e.factorial = n at hG ⊢
  obtain ⟨c, hc, H2⟩ := hG
  obtain ⟨y, hy, rfl⟩ := exists_t_pow J 0 e c (by rwa [zero_add])
  have key := norm_le_of_log (act := AI.actC) ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K hs
    ((P.ζQ 1 - 1) ^ e * ((l : Om l) ^ n * α))
    (mul_mem (pow_mem (sub_mem (zeta_mem K hs.1) (one_mem _)) _)
      (mul_mem (pow_mem (natCast_mem _ l) _) hα))
    ((((AI.ζ 1 : OC l) : PadicComplex l) - 1) ^ e * J.θ y)
    (fun σ hσ => by
      obtain ⟨a, ha⟩ := H2 σ hσ
      have hm := mul_mem_zero (q_mem (P := P) (logZl l (P.χQ σ : ℚ_[l])))
        (om_mem ((l : Om l) ^ n * α))
      have hm2 := sub_mem (act_mem σ hy) hy
      have h2 := graded T J e (add_mem hm hm2) a (by
        rw [twistedCoboundary_t_pow_mul] at ha
        convert ha using 1
        simp only [sub_self, zpow_zero, Units.val_one, map_one, map_mul, map_pow, map_natCast]
        ring)
      rw [J.θ_add _ hm _ hm2, theta_sub J (act_mem σ hy) hy, J.θ_mul _ (q_mem _) _ (om_mem _),
        theta_q, J.θ_Om, J.θ_act _ _ hy] at h2
      rw [map_mul, map_pow, map_sub, map_one, act_zeta K hs.1 hσ]
      convert h2 using 2
      rw [AI.ζ_eq]
      have e1 : (((P.ζQ 1 - 1) ^ e * ((l : Om l) ^ n * α) : Om l) : PadicComplex l) =
          (((P.ζQ 1 : Om l) : PadicComplex l) - 1) ^ e *
            (((l : Om l) ^ n * α : Om l) : PadicComplex l) := by
        have e0 : ∀ x : Om l, (x : PadicComplex l) = algebraMap (Om l) (PadicComplex l) x :=
          fun _ => rfl
        rw [e0, e0, e0, map_mul, map_pow, map_sub, map_one]
      rw [e1]
      ring)
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hnl : ‖(l : Om l) ^ n‖ = (l : ℝ) ^ (-(n : ℝ)) := by
    rw [← map_natCast (algebraMap ℚ_[l] (Om l)), ← map_pow, PadicAlgCl.norm_extends,
      Padic.norm_p_pow, ← Real.rpow_intCast]
    simp
  rw [norm_mul, norm_mul, norm_pow, norm_zeta, hnl, ← Real.rpow_natCast, ← Real.rpow_mul hl.le,
    ← mul_assoc, ← Real.rpow_add hl, ← le_div_iff₀' (Real.rpow_pos_of_pos hl _),
    ← Real.rpow_natCast, ← Real.rpow_sub hl] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring
end GlobalTheory.Cyc.ExpBound
