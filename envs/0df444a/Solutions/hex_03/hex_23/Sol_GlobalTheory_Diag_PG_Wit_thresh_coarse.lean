-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.thresh_coarse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:02.679481+00:00
-- url     : https://prove2.me/submissions/f4658e9a-9419-42e3-87d8-66565d94b6d0

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_34.hex_61.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pos
import Theorems.hex_ff.hex_56.Thm_GlobalTheory_Diag_PG_Wit_L_coarse
import Theorems.hex_6c.hex_ab.Thm_GlobalTheory_Diag_PG_Wit_X_coarse
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_Diag_PG_Wit_Y_coarse
import Theorems.hex_c1.hex_cd.Thm_GlobalTheory_Diag_PG_Wit_le_exp_of_le
import Theorems.hex_bf.hex_1c.Thm_GlobalTheory_Diag_PG_Wit_a_thresholds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution {v : ℝ} (hv : v ≤ 4096) : ThreshNums (P 1) 12 8 8 40 32 36 v 599 := by
  have hY := Y_coarse
  have hY0 : 0 < P 1 ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos (twoPow_pos _) _
  obtain ⟨a1, a2⟩ := a_thresholds (x := P 1) (eps := 12) (v := v)
    (by rw [bx, L_coarse]; exact le_exp_of_le 6 (by linarith) (by norm_num))
    (by rw [bx, L_coarse]; exact le_exp_of_le 18 (by nlinarith) (by norm_num))
  refine ⟨by rw [charpoly_eq_of_isIso]; norm_num, a1, a2, ?_, ?_, by linarith, ?_⟩
  · rw [X_coarse]; exact le_exp_of_le 15 (by linarith) (by norm_num)
  · rw [bx, L_coarse]
    have := pow_le_pow_left₀ hY0.le hY 3
    exact le_exp_of_le 50 (by linarith) (by norm_num)
  · rw [bx, L_coarse, X_coarse, charpoly_eq_of_isIso, show (4096 : ℝ) = 4080 + 16 by norm_num, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (le_exp_of_le 9 (by norm_num) (by norm_num)) (Real.exp_pos _).le
end GlobalTheory.Diag.PG.Wit
