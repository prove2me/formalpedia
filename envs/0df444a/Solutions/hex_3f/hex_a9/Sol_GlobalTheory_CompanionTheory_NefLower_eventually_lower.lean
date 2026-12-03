-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NefLower.eventually_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:57:14.960233+00:00
-- url     : https://prove2.me/submissions/f369fc17-9fd1-4692-b02d-1690ff713617

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Definitions.hex_ac.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefPlusAmpleDegree
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_d5.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSubEqChartSecOver
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_ae.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RelDimMIdealOverEqTrdeg
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
import Definitions.hex_e6.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KleimanInputUniverseZero
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_87.hex_af.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuKodaira
import Definitions.hex_95.hex_bc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaNum
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_c8.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQMono
import Definitions.hex_dc.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankLeAddOfMem
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NefLower
namespace GlobalTheory.CompanionTheory.NefLower
theorem _root_.solution (f : ℕ → ℝ) (A C : ℝ) (hA : 0 ≤ A) (d a₀ L : ℕ) (ha : 1 ≤ a₀)
    (h : ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, a₀ * m ≤ N ∧ N ≤ a₀ * m + L ∧
      A * (a₀ : ℝ) ^ (d + 1) * (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) - C * (m : ℝ) ^ d ≤ f N)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (A - ε) * (N : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ f N := by
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast (d + 1).factorial_pos
  set C' : ℝ := max C 0 with hC'
  have hlim : Tendsto (fun N : ℕ => A * (1 - (L : ℝ) / N) ^ (d + 1) -
      ((d + 1).factorial : ℝ) * C' * (1 / (N : ℝ))) atTop (𝓝 (A * (1 - 0) ^ (d + 1) -
        ((d + 1).factorial : ℝ) * C' * 0)) := by
    have h0 : Tendsto (fun N : ℕ => (L : ℝ) / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    exact (((tendsto_const_nhds.sub h0).pow (d + 1)).const_mul A).sub (h1.const_mul _)
  have hval : A * (1 - 0 : ℝ) ^ (d + 1) - ((d + 1).factorial : ℝ) * C' * 0 = A := by simp
  rw [hval] at hlim
  have hev := hlim.eventually (lt_mem_nhds (show A - ε < A by linarith))
  filter_upwards [h, hev, eventually_gt_atTop L, eventually_gt_atTop 0] with N ⟨m, hm1, hm2, hm3⟩ hN hNL hN0
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hNL' : (L : ℝ) < (N : ℝ) := by exact_mod_cast hNL
  have hfrac : (1 - (L : ℝ) / N) * N = N - L := by field_simp
  have hm1' : ((a₀ : ℝ) * m) ≤ N := by exact_mod_cast hm1
  have hm2' : (N : ℝ) ≤ a₀ * m + L := by exact_mod_cast hm2
  have ha' : (1 : ℝ) ≤ a₀ := by exact_mod_cast ha
  have hmN : (m : ℝ) ≤ N := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have hpow : ((N : ℝ) - L) ^ (d + 1) ≤ ((a₀ : ℝ) * m) ^ (d + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hCm : C * (m : ℝ) ^ d ≤ C' * (N : ℝ) ^ d := by
    have h1 : (m : ℝ) ^ d ≤ (N : ℝ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hmN _
    have h2 : C ≤ C' := le_max_left _ _
    have h3 : 0 ≤ C' := le_max_right _ _
    have h4 : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
    nlinarith
  have hNpow : (0 : ℝ) < (N : ℝ) ^ (d + 1) := pow_pos hN' _
  have key := mul_lt_mul_of_pos_right hN hNpow
  have e1 : (A * (1 - (L : ℝ) / N) ^ (d + 1) - ((d + 1).factorial : ℝ) * C' * (1 / (N : ℝ))) * (N : ℝ) ^ (d + 1) =
      A * ((N : ℝ) - L) ^ (d + 1) - ((d + 1).factorial : ℝ) * C' * (N : ℝ) ^ d := by
    rw [← hfrac, mul_pow, pow_succ (N : ℝ) d]
    field_simp
  rw [e1] at key
  have e2 : A * (a₀ : ℝ) ^ (d + 1) * (m : ℝ) ^ (d + 1) = A * ((a₀ : ℝ) * m) ^ (d + 1) := by
    rw [mul_pow]; ring
  rw [e2] at hm3
  have hAp := mul_le_mul_of_nonneg_left hpow hA
  rw [div_le_iff₀ hfac]
  have hm4 : A * ((a₀ : ℝ) * m) ^ (d + 1) - ((d + 1).factorial : ℝ) * (C * (m : ℝ) ^ d) ≤
      f N * ((d + 1).factorial : ℝ) := by
    have := mul_le_mul_of_nonneg_right hm3 hfac.le
    rw [sub_mul, div_mul_cancel₀ _ hfac.ne'] at this
    linarith
  have hCm' := mul_le_mul_of_nonneg_left hCm hfac.le
  nlinarith
end GlobalTheory.CompanionTheory.NefLower
