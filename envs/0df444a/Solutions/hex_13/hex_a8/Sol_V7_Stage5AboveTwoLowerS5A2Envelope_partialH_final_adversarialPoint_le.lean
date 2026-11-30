-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialH_final_adversarialPoint_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:02:12.050438+00:00
-- url     : https://prove2.me/submissions/08d33e52-4861-4dd3-887f-76138c0e35e7

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Theorems.hex_2a.hex_63.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_adversarialPoint_at_used
import Theorems.hex_45.hex_80.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_adversarialPoint_eq_one

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hp : 0 < p) (hT : 1 ≤ T) (hdelta : 0 < data.delta)
    (hDelta : data.Delta = (T : ℝ) ^ (-1 / p))
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1) ∧
      ResistingMaximumAt data t ∧
      (∀ x, data.partialH t x =
        max (data.partialG t x / 2) (lpNorm p x - 3 / 2))) :
    data.partialH (T - 1) (adversarialPoint data) ≤ -data.Delta / 2 := by
  have hlast : T - 1 < T := by omega
  have hTreal : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hDeltaPos : 0 < data.Delta := by rw [hDelta]; positivity
  have hDeltaLe : data.Delta ≤ 1 := by
    rw [hDelta]
    exact Real.rpow_le_one_of_one_le_of_nonpos hTreal
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
  have hnorm := lpNorm_adversarialPoint_eq_one data hp hT hDelta
    (fun t ht => ⟨(hsteps t ht).1, (hsteps t ht).2.1⟩)
  obtain ⟨i, hiLast, hiEq⟩ := (hsteps (T - 1) hlast).2.2.1
    (adversarialPoint data) |>.2
  have hiT : i < T := lt_of_le_of_lt hiLast hlast
  have hG : data.partialG (T - 1) (adversarialPoint data) ≤ -data.Delta := by
    rw [hiEq, adversarialPoint_at_used data
      (fun t ht => (hsteps t ht).1) hiT]
    rcases (hsteps i hiT).2.1 with hxi | hxi <;> rw [hxi] <;> norm_num
    all_goals nlinarith [mul_nonneg (Nat.cast_nonneg i) hdelta.le]
  rw [(hsteps (T - 1) hlast).2.2.2, hnorm]
  apply max_le
  · linarith
  · norm_num at ⊢
    linarith
end V7.Stage5AboveTwoLowerS5A2Envelope
