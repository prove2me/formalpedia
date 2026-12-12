-- Prove2me | Definitions.hex_c4.hex_31.Def_MOAIProbabilityMatroidProphetPivotsScores
-- name    : MOAIProbabilityMatroidProphetPivotsScores
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:24:42.408566+00:00
-- url     : https://prove2.me/theorems/c4318e0b-fb62-5c0c-882d-0dc3b22948b6
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Pivots.Scores
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Pivots.Scores` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Pivots/Scores.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OAI

namespace MatroidProphet
namespace Pivots

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

lemma sum_positive_iff_pivot_positive (s : Finset α) (w : α → ℝ) {p : α}
    (hp : p ∈ s) (hdom : ∑ i ∈ s.erase p, |w i| < |w p|) :
    0 < ∑ i ∈ s, w i ↔ 0 < w p := by
  have habs : |∑ i ∈ s.erase p, w i| ≤ ∑ i ∈ s.erase p, |w i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hbounds := abs_le.mp habs
  have hsum : (∑ i ∈ s, w i) = (∑ i ∈ s.erase p, w i) + w p :=
    (Finset.sum_erase_add _ _ hp).symm
  rw [hsum]
  by_cases hwp : 0 ≤ w p
  · rw [abs_of_nonneg hwp] at hdom
    constructor <;> intro h <;> linarith
  · rw [abs_of_neg (lt_of_not_ge hwp)] at hdom
    constructor <;> intro h <;> linarith

lemma sum_negative_iff_pivot_negative (s : Finset α) (w : α → ℝ) {p : α}
    (hp : p ∈ s) (hdom : ∑ i ∈ s.erase p, |w i| < |w p|) :
    (∑ i ∈ s, w i) < 0 ↔ w p < 0 := by
  have h := sum_positive_iff_pivot_positive s (fun i => -w i) hp (by simpa using hdom)
  simpa only [Finset.sum_neg_distrib, neg_pos] using h

lemma sum_range_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ)^i = 2^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma sum_two_pow_lt (s : Finset ℕ) (k : ℕ) (hsk : ∀ i ∈ s, i < k) :
    (∑ i ∈ s, (2 : ℝ)^i) < 2^k := by
  have hsub : s ⊆ Finset.range k := fun i hi => Finset.mem_range.mpr (hsk i hi)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => show 0 ≤ (2 : ℝ)^i from pow_nonneg (by norm_num) _)
  rw [sum_range_two_pow] at hle
  linarith

lemma sum_signed_powers_positive_iff (s : Finset ℕ) (w : ℕ → ℝ) {p : ℕ}
    (hp : p ∈ s) (hmax : ∀ i ∈ s, i ≤ p) (hw : ∀ i ∈ s, |w i| = 2^i) :
    0 < ∑ i ∈ s, w i ↔ 0 < w p := by
  apply sum_positive_iff_pivot_positive s w hp
  rw [hw p hp]
  calc
    (∑ i ∈ s.erase p, |w i|) = ∑ i ∈ s.erase p, (2 : ℝ)^i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hw i (Finset.mem_of_mem_erase hi)
    _ < 2^p := sum_two_pow_lt _ _ (fun i hi =>
      lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi))

lemma sum_positive_iff_max_exponent (s : Finset α) (w : α → ℝ) (exponent : α → ℕ)
    (hinj : Function.Injective exponent) {p : α} (hp : p ∈ s)
    (hmax : ∀ i ∈ s, i ≠ p → exponent i < exponent p)
    (hw : ∀ i ∈ s, |w i| = 2 ^ exponent i) :
    0 < ∑ i ∈ s, w i ↔ 0 < w p := by
  apply sum_positive_iff_pivot_positive s w hp
  rw [hw p hp]
  calc
    (∑ i ∈ s.erase p, |w i|) = ∑ i ∈ s.erase p, (2 : ℝ) ^ exponent i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hw i (Finset.mem_of_mem_erase hi)
    _ = ∑ j ∈ (s.erase p).image exponent, (2 : ℝ) ^ j := by
      rw [Finset.sum_image]
      intro i _ j _ hij
      exact hinj hij
    _ < 2 ^ exponent p := by
      apply sum_two_pow_lt
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

end Pivots
end MatroidProphet

end OAI


