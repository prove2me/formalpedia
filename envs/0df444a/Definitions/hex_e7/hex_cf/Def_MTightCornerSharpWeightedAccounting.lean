-- Prove2me | Definitions.hex_e7.hex_cf.Def_MTightCornerSharpWeightedAccounting
-- name    : MTightCornerSharpWeightedAccounting
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:32:44.083658+00:00
-- url     : https://prove2.me/theorems/e7cf309c-2caa-51af-9ab4-8e5a6129b7ac
-- title:
--   Matroid prophet module Submission.TightCorner.SharpWeightedAccounting
-- statement:
--   Module `Submission.TightCorner.SharpWeightedAccounting` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/SharpWeightedAccounting.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_b8.hex_73.Def_MOAIProbabilityMatroidProphetWeightedAccounting
import Definitions.hex_b1.hex_9d.Def_MOAIProbabilityMatroidProphetRounding

/-! Sharp geometric conversion of cumulative rank counts to rounded value.
Retaining `(B - 1) / B` rather than the coarse `1 / 2` is essential at the record. -/

namespace TightCorner
open OAI.MatroidProphet Finset

lemma beta_mul_sum_zpow_le (B : ℝ) (hB : 1 < B) (s : Finset ℤ) (l : ℤ)
    (hsl : ∀ i ∈ s, i ≤ l) :
    ((B - 1) / B) * (∑ i ∈ s, B ^ i) ≤ B ^ l := by
  have hp : 0 < B := zero_lt_one.trans hB
  have hd : 0 < B - 1 := sub_pos.mpr hB
  have hs := (sum_zpow_lt_upper B hB s (l+1) (fun i hi => by
    have := hsl i hi
    omega)).le
  rw [zpow_add_one₀ hp.ne'] at hs
  calc
    _ ≤ ((B - 1) / B) * (B ^ l * B / (B - 1)) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hd.le hp.le)
    _ = _ := by
      field_simp [hp.ne', hd.ne']
      <;> ring

/-- Each accepted element pays once for all analyzed levels at or below its level. -/
theorem sharp_cumulative_weight_bound {α : Type*} [DecidableEq α]
    (B : ℝ) (hB : 1 < B) (A : Finset α) (level : α → ℤ) (analyzed : Finset ℤ) :
    ((B - 1) / B) *
      (∑ i ∈ analyzed, B ^ i * ((A.filter (fun e => i ≤ level e)).card : ℝ)) ≤
      ∑ e ∈ A, B ^ level e := by
  classical
  have heq : (∑ i ∈ analyzed, B ^ i * ((A.filter (fun e => i ≤ level e)).card : ℝ)) =
      ∑ e ∈ A, ∑ i ∈ analyzed with i ≤ level e, B ^ i := by
    simp_rw [sum_filter]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← sum_filter]
    simp [mul_comm]
  rw [heq, mul_sum]
  exact sum_le_sum fun e _ => beta_mul_sum_zpow_le B hB _ _
    (fun i hi => (mem_filter.mp hi).2)

theorem sharp_cumulative_option_weight_bound {α : Type*} [DecidableEq α]
    (B : ℝ) (hB : 1 < B) (A : Finset α) (level : α → Option ℤ) (analyzed : Finset ℤ) :
    ((B - 1) / B) *
      (∑ i ∈ analyzed, B ^ i * ((A.filter (fun e => ∃ j, level e = some j ∧ i ≤ j)).card : ℝ)) ≤
      ∑ e ∈ A, levelWeight B (level e) := by
  classical
  let P := A.filter (fun e => level e ≠ none)
  have hfilter (i : ℤ) : P.filter (fun e => i ≤ (level e).getD 0) =
      A.filter (fun e => ∃ j, level e = some j ∧ i ≤ j) := by
    ext e
    cases he : level e <;> simp [P, he]
  have hsum : (∑ e ∈ P, B ^ (level e).getD 0) = ∑ e ∈ A, levelWeight B (level e) := by
    unfold P
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    cases level e <;> simp [levelWeight]
  simpa only [hfilter, hsum] using
    sharp_cumulative_weight_bound B hB P (fun e => (level e).getD 0) analyzed

end TightCorner


