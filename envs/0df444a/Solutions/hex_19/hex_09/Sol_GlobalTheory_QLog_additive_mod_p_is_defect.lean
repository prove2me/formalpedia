-- Prove2me | solution 1 for GlobalTheory.QLog.additive_mod_p_is_defect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:09:34.979225+00:00
-- url     : https://prove2.me/submissions/a780e8f4-3cbb-4782-8b0f-9b6b0e50c23e

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoboundaryRepresentativeCocycleRulesStatement
import Definitions.hex_61.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefectCompatStatement
import Definitions.hex_c4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealOfPowerSeriesIffImage
import Definitions.hex_03.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesLiftQuotient
import Definitions.hex_91.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemAStatement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSeriesOfCoboundaryDvdPStatement
import Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveModPrimeEqQuasiLogarithmDefect
import Theorems.hex_a5.hex_47.Thm_GlobalTheory_QLog_DefectSurj_nmul_const
import Theorems.hex_57.hex_d8.Thm_GlobalTheory_QLog_DefectSurj_powerSeriesPullbackTwoGroups_add_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e4.hex_11.Thm_GlobalTheory_NMul_nmul_const
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_b8.Thm_GlobalTheory_T_coeff_mem_of_coeff_cob1_mem
import Theorems.hex_80.hex_d5.Thm_GlobalTheory_T_defect_ev_succ_eq_mulP_add_p_pow_smul
import Theorems.hex_4c.hex_8d.Thm_GlobalTheory_T_exists_formalSeries_of_coboundary_dvd_p
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_T_integral_coboundary_representative_cocycle_rules
import Theorems.hex_42.hex_e3.Thm_GlobalTheory_T_symmetricCocycle_modIdeal_eq_coboundary_quasiLog
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_52.hex_4b.Thm_GlobalTheory_mvPowerSeries_lift_quotient
import Theorems.hex_b9.hex_be.Thm_GlobalTheory_series_in_ideal_iff_image
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog
namespace GlobalTheory.QLog
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (b : G.A 1) (z : G.A 1 ⊗[O] G.A 1), cobOne O (G.A 1) b = (p : O) • z → ∃ (f : MvPowerSeries (Fin d) E) (s : MvPowerSeries (Fin d) O) (y : G.A 1), QL c.μ ⊤ f ∧ map (algebraMap O E) s = defect c.μ p f ∧ c.ev 1 s = b + (p : O) • y := by
  intro p _ O E _ _ _ hF G d c b z hb
  obtain ⟨κ, B, y, h0, h2, hsw, hB, hev⟩ := GlobalTheory.T.exists_formalSeries_of_coboundary_dvd_p p O G d c (-b) (-z)
    (by rw [map_neg, hb, smul_neg])
  obtain ⟨f, hf, -, hin⟩ := GlobalTheory.T.symmetricCocycle_modIdeal_eq_coboundary_quasiLog p O E hF d c.μ c.isLaw (p : O) dvd_rfl κ h0 h2 hsw
  obtain ⟨t, ht, hmt⟩ := (GlobalTheory.series_in_ideal_iff_image O E _ _ _).1.1 hin
  obtain ⟨h, rfl⟩ := ((GlobalTheory.mvPowerSeries_lift_quotient O _ ⊤).2.2 (p : O) t).1
    (fun α => Ideal.mem_span_singleton.1 (ht α))
  have hκ : map (algebraMap O E) (κ + (p : O) • h) = cob1 (up E c.μ) f := by
    rw [map_add, hmt]; abel
  obtain ⟨s, hs, -⟩ := (GlobalTheory.T.defect_ev_succ_eq_mulP_add_p_pow_smul p O E hF G d c f hf).1 p
  have hc := ((GlobalTheory.T.integral_coboundary_representative_cocycle_rules O E d c.μ c.isLaw hF.inj f _ hκ).2.2 p s hs).1
  rw [DefectSurj.powerSeriesPullbackTwoGroups_add_smul (DefectSurj.nmul_const c.isLaw.const p)] at hc
  obtain ⟨u, hu⟩ := ((GlobalTheory.mvPowerSeries_lift_quotient O _ ⊤).2.2 (p : O) _).1 hB
  have hsum : cob1 c.μ (s + B) =
      (p : O) • (κ + (p : O) • h - pull2 (nmul c.μ p) h + u) := by
    rw [formalCoboundary_add c.isLaw.const, hc, smul_add _ _ u, smul_sub, ← hu]; abel
  have hdiv := GlobalTheory.T.coeff_mem_of_coeff_cob1_mem p O G d c (Ideal.span {(p : O)}) (Ideal.mem_span_singleton_self _)
    (s + B) (fun α => Ideal.mem_span_singleton.2
      (((GlobalTheory.mvPowerSeries_lift_quotient O _ ⊤).2.2 (p : O) _).2 ⟨_, hsum⟩ α))
  obtain ⟨w, hw⟩ := ((GlobalTheory.mvPowerSeries_lift_quotient O _ ⊤).2.2 (p : O) _).1
    (fun α => Ideal.mem_span_singleton.1 (hdiv α))
  refine ⟨f, s, c.ev 1 w - y, hf, hs, ?_⟩
  have := congrArg (c.ev 1) hw
  rw [map_add, map_smul, hev] at this
  rw [smul_sub, ← this]; abel
end GlobalTheory.QLog
