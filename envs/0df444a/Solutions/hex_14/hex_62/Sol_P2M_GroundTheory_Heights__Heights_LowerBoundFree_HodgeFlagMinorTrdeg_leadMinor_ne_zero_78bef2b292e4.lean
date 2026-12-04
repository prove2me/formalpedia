-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_leadMinor_ne_zero_78bef2b292e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:31.680625+00:00
-- url     : https://prove2.me/submissions/f11b334d-2bd5-4e78-89d2-475638bbcd9d

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_33.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_congr_a1a7b556f46a
import Theorems.hex_b0.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_block_f5f46acb9a70
import Theorems.hex_b4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_zero_block_767b806c9100
import Theorems.hex_f7.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_topLeft_eq_c7538a4e5fba
import Theorems.hex_e1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_botRight_eq_0dfb306f4e5f
import Theorems.hex_cd.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_det_genMatFr_ne_zero_9ac6a0f33e38
import Theorems.hex_cb.hex_68.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_mapAlg_02373c15be57
import Theorems.hex_53.hex_59.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_det_mapAlg_2fc6bc9fef85
import Theorems.hex_c8.hex_70.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivot_indep_1a68c8fa3328


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)
include h
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution (τ : Ψ) (A : Fin (n - 1)) : leadMinor (genMat0Fr F Ψ n j τ) A ≠ 0 := by
  by_cases hA : (A : ℕ) < j
  · have e := pivotMinor_congr (genMat0Fr F Ψ n j τ) (genMatFr F Ψ n τ)
      (fun r c _ hc => by simp [genMat0Fr, Nat.not_le.2 hc]) A (Fin.castLE (Nat.sub_le n 1) A) hA (by simpa using hA)
    rw [leadMinor, e]
    exact (FlagRatioTrdeg.pivot_indep F Ψ n).ne_zero (τ, ⟨A, ⟨Fin.castLE (Nat.sub_le n 1) A, by simp⟩⟩)
  · have hA' : j ≤ (A : ℕ) := Nat.le_of_not_lt hA
    let a : Fin (n - j - 1) := ⟨A - j, by have := A.2; omega⟩
    rw [leadMinor, pivotMinor_block h _ (zero_block F Ψ τ) a (Fin.castLE (Nat.sub_le (n - j) 1) a) A _
      (by simp [a]; omega) (by simp [a]; omega)]
    refine mul_ne_zero ?_ ?_
    · rw [topLeft_eq, det_mapAlg]
      exact (map_ne_zero _).2 (det_genMatFr_ne_zero F Ψ j τ)
    · rw [botRight_eq, pivotMinor_mapAlg]
      exact (map_ne_zero _).2
        ((FlagRatioTrdeg.pivot_indep F Ψ (n - j)).ne_zero (τ, ⟨a, ⟨Fin.castLE (Nat.sub_le (n - j) 1) a, by simp⟩⟩))
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
