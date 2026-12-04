-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_SiuZB_of_kodaira_87e42c87b98b
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:44:27.907683+00:00
-- url     : https://prove2.me/submissions/75cb6b4c-7fc6-47af-b9e4-ea874aecec2f

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_2b.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaGeneric
import Definitions.hex_83.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionGrowth
import Definitions.hex_e9.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefShiftPolynomial
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneQuotientBound
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
import Definitions.hex_03.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfRemaining
import Theorems.hex_70.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartDenominator_proof_bf9949ab67ca
import Theorems.hex_81.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_proof_864e016f3310
import Theorems.hex_38.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
import Theorems.hex_24.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumIsFieldIntersection_full_0557d8ce7b6a
import Theorems.hex_f9.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUnique_full_7fc55abaafba
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.HilbertSamuel

theorem solution (hK : KodairaGeneric.Statement) : KH.SiuZStatement := by
  have hZ := GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.proof
  intro K _ ι _ Ω _ _ y D α I hI hV hB hNef hPos
  classical

  have hagree : ∀ (V : Ideal (MRingOver ℚ ι)) (n : ℕ) (L : Fin n → K → ℤ), IsProjVarF V n →
      I V n L = NumbersDVR.intNum ℚ V L := by
    obtain ⟨I₀, -, h₀⟩ := Targets.ExistsUnique.full ℚ ι
    intro V n L hVn
    rw [h₀ I hI V n L hVn, h₀ _ (NumbersDVR.IntNumIsFieldIntersection.full ℚ K ι) V n L hVn]
  have hG : IsProjVarF (KH.genIdeal y) D := isProjVarF_map_of_isArithVar hV
  have hdeg : 0 < genDeg (mCoordIdeal y) D α := by
    have h := hagree _ D (fun _ => α) hG
    rw [h] at hPos
    exact hPos

  obtain ⟨k, e, hk, he, hmem⟩ :
      ∃ (k : ℕ) (e : Ω), 1 ≤ k ∧ e ≠ 0 ∧ e ∈ chartLatQ y ((k : ℤ) • α - 1) 1 := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · have hr := hZ K ι Ω y ((1 : ℕ) • α - 1) 1 hV
      have hg : genDeg (mCoordIdeal y) 0 ((1 : ℕ) • α - 1) = genDeg (mCoordIdeal y) 0 α := by
        unfold genDeg
        congr 1
        funext j
        exact j.elim0
      rw [hg] at hr
      have hpos : 0 < Module.finrank ℚ (chartLatQ y ((1 : ℕ) • α - 1) 1) := by
        have : (0 : ℤ) < Module.finrank ℚ (chartLatQ y ((1 : ℕ) • α - 1) 1) := by rw [hr]; exact hdeg
        exact_mod_cast this
      have := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨⟨e, he⟩, hne⟩ := exists_ne (0 : chartLatQ y ((1 : ℕ) • α - 1) 1)
      refine ⟨1, e, le_rfl, fun h => hne ?_, by simpa using he⟩
      exact Subtype.ext h
    · have hnef : NefOnGenericDeg (mCoordIdeal y) α := by
        intro W hW hPW
        have hWq : IsProjVarF (W.map (MvPolynomial.map (Int.castRingHom ℚ))) 1 :=
          isProjVarF_map_of_isArithVar (D := 1) hW
        have h := hNef _ hWq (Ideal.map_mono hPW)
        rw [hagree _ 1 _ hWq] at h
        unfold genDeg
        convert h using 2
        funext j
        fin_cases j
        rfl
      exact hK K ι Ω y D α hD hV hB hnef hdeg

  obtain ⟨n, hn, hns⟩ := ChartDenominator.proof K ι Ω y ((k : ℤ) • α - 1) 1 e hmem
  have hn0 : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨k, hk, (n : Ω) * e, ?_, mul_ne_zero hn0 he⟩
  have hfun : (fun κ => (k : ℤ) * α κ - 1) = (k : ℤ) • α - 1 := by
    funext κ
    simp
  rw [hfun]
  exact hns
