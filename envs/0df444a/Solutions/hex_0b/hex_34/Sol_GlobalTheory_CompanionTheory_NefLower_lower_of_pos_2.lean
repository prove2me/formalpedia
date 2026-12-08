-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.NefLower.lower_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:47:37.086477+00:00
-- url     : https://prove2.me/submissions/63d46079-5bed-4929-a6c4-ff62317d687c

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
import Theorems.hex_3f.hex_a9.Thm_GlobalTheory_CompanionTheory_NefLower_eventually_lower
import Theorems.hex_f2.hex_de.Thm_GlobalTheory_CompanionTheory_NefLower_finrank_le_add_of_mem
import Theorems.hex_dd.hex_6e.Thm_GlobalTheory_CompanionTheory_NefLower_pow_mem_chartLatQ
import Theorems.hex_cb.hex_ac.Thm_GlobalTheory_CompanionTheory_NefLower_count_lower
import Theorems.hex_8c.hex_f7.Thm_GlobalTheory_CompanionTheory_ChartSections_finrank_chartLatQ_mono
import Theorems.hex_f7.hex_81.Thm_GlobalTheory_CompanionTheory_GenericFibre_finiteDimensional_chartLatQ
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_43.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_coord_ne_zero_of_not_mem_7111526e5e72
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_70.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_Stair_DblData_Good_ha0_e2d278d1ebf2
import Theorems.hex_f4.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_Staircase_DblData_Good_ha0_aefa022df884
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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
namespace GlobalTheory.CompanionTheory.NefLower
theorem _root_.solution (hK : VeryAmpleNefPlusAmple.Statement) (hS : SectionCount.Statement)
    (hKod : KodairaGeneric.Statement)
    (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (d : ℕ) (a b : K → ℤ) (hV : IsArithVar (mCoordIdeal y) (d + 1 + 1))
    (hB : Birational y) (hN : NefOnGenericDeg (mCoordIdeal y) a) (ε : ℝ) (hε : 0 < ε)
    (hpos : ε < (genDeg (mCoordIdeal y) (d + 1) a : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ((genDeg (mCoordIdeal y) (d + 1) a : ℝ) - ε) * (N : ℝ) ^ (d + 1) /
        ((d + 1).factorial : ℝ) ≤ (Module.finrank ℚ (chartLatQ y ((N : ℤ) • a + b) 1) : ℝ) := by
  have hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := fun k =>
    (hV.2.1.2.2 k).imp fun i hi => LiftBirationalNef.coord_ne_zero_of_not_mem hi
  obtain ⟨δ, hδ0, hδ1⟩ := exists_rat_btwn hε
  have hδ0' : 0 < δ := by exact_mod_cast hδ0
  obtain ⟨a₀, C, ha, hcount⟩ := count_lower hK hS K ι Ω y d a hV hN δ hδ0'
  have hGpos : 0 < genDeg (mCoordIdeal y) (d + 1) a := by
    have : (0 : ℝ) < (genDeg (mCoordIdeal y) (d + 1) a : ℝ) := hε.trans hpos
    exact_mod_cast this
  obtain ⟨k, e, hk, he0, he⟩ := hKod K ι Ω y (d + 1) a (by omega) hV hB hN hGpos
  obtain ⟨B, hB'⟩ : ∃ B : ℕ, ∀ r : ℕ, r < a₀ → ∀ κ, -(B : ℤ) ≤ (r : ℤ) * a κ + b κ := by
    refine ⟨∑ κ, (a₀ * (a κ).natAbs + (b κ).natAbs), fun r hr κ => ?_⟩
    have h1 : a₀ * (a κ).natAbs + (b κ).natAbs ≤ ∑ κ, (a₀ * (a κ).natAbs + (b κ).natAbs) :=
      Finset.single_le_sum (f := fun κ => a₀ * (a κ).natAbs + (b κ).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ κ)
    have h1' : (a₀ : ℤ) * |a κ| + |b κ| ≤ ((∑ κ, (a₀ * (a κ).natAbs + (b κ).natAbs) : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast h1
    have h2 : -|b κ| ≤ b κ := neg_abs_le _
    have h3 : -|a κ| ≤ a κ := neg_abs_le _
    have h4 : (r : ℤ) ≤ a₀ := by exact_mod_cast hr.le
    have h5 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
    have h6 : (0 : ℤ) ≤ |a κ| := abs_nonneg _
    nlinarith
  have ha0 : 0 < a₀ := ha
  have hmain := eventually_lower
    (fun N : ℕ => (Module.finrank ℚ (chartLatQ y ((N : ℤ) • a + b) 1) : ℝ))
    ((genDeg (mCoordIdeal y) (d + 1) a : ℝ) - (δ : ℝ)) C (by linarith) d a₀ (a₀ * (B * k) + a₀) ha ?_
    (ε - δ) (by linarith)
  · have e' : (genDeg (mCoordIdeal y) (d + 1) a : ℝ) - (δ : ℝ) - (ε - δ) =
        (genDeg (mCoordIdeal y) (d + 1) a : ℝ) - ε := by ring
    rw [e'] at hmain
    exact hmain
  · filter_upwards [eventually_ge_atTop (a₀ * (B * k + 1))] with N hN1
    have hNr : a₀ * (N / a₀) + N % a₀ = N := Nat.div_add_mod N a₀
    have hr : N % a₀ < a₀ := Nat.mod_lt _ ha0
    have hn : B * k + 1 ≤ N / a₀ := (Nat.le_div_iff_mul_le ha0).2 (by rw [Nat.mul_comm]; exact hN1)
    obtain ⟨m, hm⟩ : ∃ m, N / a₀ = m + B * k := ⟨N / a₀ - B * k, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmul : a₀ * (N / a₀) = a₀ * m + a₀ * (B * k) := by rw [hm, Nat.mul_add]
    refine ⟨m, by omega, by omega, ?_⟩
    refine (hcount m hm1).trans ?_
    have hce := pow_mem_chartLatQ y ((k : ℤ) • a - 1) e he (a₀ * B)
    have hfd := fun β => GlobalTheory.CompanionTheory.GenericFibre.finiteDimensional_chartLatQ K ι Ω y (d + 1) β hV
    have s1 := finrank_le_add_of_mem y (((m * a₀ : ℕ) : ℤ) • a) (((a₀ * B : ℕ) : ℤ) • ((k : ℤ) • a - 1))
      (e ^ (a₀ * B)) (pow_ne_zero _ he0) hce (hfd _)
    have hle : (((m * a₀ : ℕ) : ℤ) • a + ((a₀ * B : ℕ) : ℤ) • ((k : ℤ) • a - 1)) ≤ (N : ℤ) • a + b := by
      intro κ
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      have hNz : (N : ℤ) = (a₀ : ℤ) * (m + B * k) + ((N % a₀ : ℕ) : ℤ) := by
        have : N = a₀ * (m + B * k) + N % a₀ := by rw [← hm]; exact hNr.symm
        exact_mod_cast this
      have hb := hB' (N % a₀) hr κ
      have hBB : (B : ℤ) ≤ (a₀ : ℤ) * B := by
        have : B ≤ a₀ * B := Nat.le_mul_of_pos_left _ ha0
        exact_mod_cast this
      have hdiff : (N : ℤ) * a κ + b κ - (((m * a₀ : ℕ) : ℤ) * a κ + ((a₀ * B : ℕ) : ℤ) * ((k : ℤ) * a κ - 1)) =
          ((N % a₀ : ℕ) : ℤ) * a κ + b κ + (a₀ : ℤ) * B := by
        rw [hNz]; push_cast; ring
      linarith
    have s2 := GlobalTheory.CompanionTheory.ChartSections.finrank_chartLatQ_mono K ι Ω y _ ((N : ℤ) • a + b) hnz hle (hfd _)
    exact_mod_cast s1.trans s2
end GlobalTheory.CompanionTheory.NefLower
