-- Prove2me | Definitions.hex_4e.hex_79.Def_WSubmissionThreeSumWeightedModuli
-- name    : WSubmissionThreeSumWeightedModuli
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:13:17.725536+00:00
-- url     : https://prove2.me/theorems/4e79c675-ec1d-559b-b8f6-f20dcdfde4f0
-- title:
--   W module Submission.ThreeSum.WeightedModuli
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_4f.hex_81.Def_WSubmissionThreeSumAuxiliary
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Weighted counting with possibly shared prime factors

For prime `p`, simultaneous divisibility by `q` and `p` is tested at `q`
when `p ∣ q`, and at `q*p` otherwise. This executable branch permits one
finite prime pool to supply both contraction and auxiliary tests.
-/

namespace ThreeSum.WeightedModuli

open Finset Arithmetic
open scoped BigOperators

def joint (q p : ℕ) : ℕ := if p ∣ q then q else q * p

theorem joint_le_mul (q p : ℕ) (hp : 1 ≤ p) : joint q p ≤ q * p := by
  unfold joint
  split
  · exact Nat.le_mul_of_pos_right q hp
  · exact le_rfl

theorem joint_positive {q p : ℕ} (hq : 0 < q) (hp : Nat.Prime p) :
    0 < joint q p := by
  unfold joint
  split
  · exact hq
  · exact Nat.mul_pos hq hp.pos

theorem joint_dvd_iff (q p : ℕ) (hp : Nat.Prime p) (z : ℤ) :
    (joint q p : ℤ) ∣ z ↔ (q : ℤ) ∣ z ∧ (p : ℤ) ∣ z := by
  by_cases h : p ∣ q
  · simp only [joint, if_pos h]
    exact ⟨fun hz => ⟨hz, (Int.natCast_dvd_natCast.mpr h).trans hz⟩, fun hz => hz.1⟩
  · simp only [joint, if_neg h, Nat.cast_mul]
    have hc : IsCoprime (q : ℤ) (p : ℤ) :=
      ((hp.coprime_iff_not_dvd.mpr h).symm).isCoprime
    obtain ⟨u, v, huv⟩ := hc
    exact mul_dvd_iff_of_bezout ⟨u, v, huv⟩

theorem weighted_indicator (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p)
    (q : ℕ) (z : ℤ) :
    (if (q : ℤ) ∣ z then missWeight (Auxiliary.moduli C) z else 0) +
      (∑ p ∈ C, dividesIndicator (joint q p) z) =
      C.card * dividesIndicator q z := by
  have hmod : (∑ p ∈ C, dividesIndicator (p : ℤ) z) =
      ∑ p ∈ Auxiliary.moduli C, dividesIndicator p z := by
    rw [Auxiliary.moduli, Finset.sum_image]
    intro a ha b hb heq
    exact Nat.cast_injective heq
  by_cases hq : (q : ℤ) ∣ z
  · have hjoint : (∑ p ∈ C, dividesIndicator (joint q p) z) =
        ∑ p ∈ C, dividesIndicator (p : ℤ) z := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [dividesIndicator, joint_dvd_iff q p (hC p hp), hq]
    rw [if_pos hq, hjoint, hmod]
    simpa [dividesIndicator, hq, Auxiliary.moduli_card] using
      missWeight_add_hits (Auxiliary.moduli C) z
  · have hjoint : (∑ p ∈ C, dividesIndicator (joint q p) z) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [dividesIndicator, joint_dvd_iff q p (hC p hp), hq]
    rw [if_neg hq, hjoint]
    simp [dividesIndicator, hq]

theorem weighted_count_add {ι : Type*} (T : Finset ι) (difference : ι → ℤ)
    (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p) (q : ℕ) :
    weightedFalseCount T difference (Auxiliary.moduli C) q +
      (∑ p ∈ C, modCount T difference (joint q p)) =
      C.card * modCount T difference q := by
  unfold weightedFalseCount modCount
  calc
    _ = ∑ i ∈ T, ((if (q : ℤ) ∣ difference i then
        missWeight (Auxiliary.moduli C) (difference i) else 0) +
        ∑ p ∈ C, dividesIndicator (joint q p) (difference i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = ∑ i ∈ T, C.card * dividesIndicator q (difference i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact weighted_indicator C hC q (difference i)
    _ = _ := by rw [Finset.mul_sum]

theorem weighted_count_eq {ι : Type*} (T : Finset ι) (difference : ι → ℤ)
    (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p) (q : ℕ) :
    weightedFalseCount T difference (Auxiliary.moduli C) q =
      C.card * modCount T difference q -
        (∑ p ∈ C, modCount T difference (joint q p)) := by
  have h := weighted_count_add T difference C hC q
  omega

end ThreeSum.WeightedModuli
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


