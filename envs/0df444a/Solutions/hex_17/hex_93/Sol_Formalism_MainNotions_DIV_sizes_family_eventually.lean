-- Prove2me | solution 1 for Formalism.MainNotions.DIV.sizes_family_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:30:16.659169+00:00
-- url     : https://prove2.me/submissions/bacfbbd2-6b60-44b6-8b57-0320e41a00a3

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_b9.hex_e4.Thm_Formalism_MainNotions_DIV_log_four_mul_le_rpow
import Theorems.hex_5c.hex_89.Thm_Formalism_MainNotions_DIV_sizes_of_magnitudes
import Theorems.hex_da.hex_10.Thm_Formalism_MainNotions_DIV_CsFn_cOut
import Theorems.hex_8a.hex_c4.Thm_Formalism_MainNotions_FamP_params_CYL
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (hTu : Formalism.MainNotions.TuSize Fm) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ _ : Fm.x1 < x, ∀ i : Fm.Ix x,
      placeRankTwoOne.Sizes (Fm.D x i) (Fm.L x i) (CsFn Fm.cOut) := by
  obtain ⟨xT, hT⟩ := hTu
  have he : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    rw [← Fm.L_eps 0 i]; exact (Fm.L 0 i).sc.eps_pos
  refine ⟨max xT (max (Real.exp (Real.exp 1)) ((2 / eps + 2) ^ (2 / eps))), fun x hx h1 i => ?_⟩
  have ha : xT ≤ x := le_trans (le_max_left _ _) hx
  have hb : Real.exp (Real.exp 1) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hc : (2 / eps + 2) ^ (2 / eps) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : 1 < x := lt_trans Fm.one_lt_family_threshold h1
  rw [CsFn_cOut]
  refine sizes_of_magnitudes _ _ (Fm.params x h1 i) (Fm.sizes x h1 i) _ Fm.CTu ?_ ?_ ?_ (hT x ha i).2 ?_ ?_
  · rw [Fm.params_CYL x h1 i]; exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · rw [Fm.Cc_eq x i]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · unfold Scale.L
    rw [Fm.L_x x i h1, Fm.L_eps x i]
    exact log_four_mul_le_rpow eps x he hx1 hc
  · rw [Fm.L_x x i h1]
    have h2 : Real.exp 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact hb
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h2)]; exact h2
end Formalism.MainNotions.DIV
