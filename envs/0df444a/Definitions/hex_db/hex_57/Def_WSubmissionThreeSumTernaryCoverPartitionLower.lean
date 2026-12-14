-- Prove2me | Definitions.hex_db.hex_57.Def_WSubmissionThreeSumTernaryCoverPartitionLower
-- name    : WSubmissionThreeSumTernaryCoverPartitionLower
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:31:37.688352+00:00
-- url     : https://prove2.me/theorems/db57944f-5cf9-5d15-828f-e80eb3e687a3
-- title:
--   W module Submission.ThreeSum.TernaryCoverPartitionLower
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_36.hex_98.Def_WSubmissionThreeSumBinomialEntropy
import Definitions.hex_1a.hex_6f.Def_WSubmissionThreeSumLocalCoverBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Elementary finite lower bounds for balanced local partitions -/

namespace ThreeSum.TernaryCoverPartitionLower

open BinomialEntropy LocalCoverBounds

theorem three_pow_le_weighted_choose (s : ℕ) :
    3 ^ (3*s) ≤ (3*s+1) * (3*s).choose s * 2 ^ (2*s) := by
  by_cases hs : s = 0
  · subst s; norm_num
  have h := (weight_bounds (n := 3*s) (k := s) (by omega)).2
  have hsub : 3*s-s = 2*s := by omega
  unfold weight at h
  rw [hsub] at h
  have hn : (3*s) ^ (3*s) ≤ (3*s+1) * ((3*s).choose s * s^s * (2*s)^(2*s)) := by
    exact_mod_cast h
  have he : s^s*s^(2*s) = s^(3*s) := by rw [← pow_add]; congr 1; omega
  have ht : 3^(3*s)*s^(3*s) ≤ ((3*s+1)*(3*s).choose s*2^(2*s))*s^(3*s) := by
    calc
      _ = (3*s)^(3*s) := (mul_pow _ _ _).symm
      _ ≤ (3*s+1)*(3*s).choose s*s^s*(2*s)^(2*s) := by simpa [Nat.mul_assoc] using hn
      _ = _ := by rw [mul_pow]; rw [← he]; ring
  exact Nat.le_of_mul_le_mul_right ht (Nat.pow_pos (Nat.pos_of_ne_zero hs))

theorem three_pow_le_balanced_partitions (s : ℕ) :
    3 ^ (3*s) ≤ (3*s+1)*(2*s+1)*((3*s).choose s*(2*s).choose s) := by
  have h2 := groupSize_lower s
  have h3 := three_pow_le_weighted_choose s
  calc
    _ ≤ (3*s+1)*(3*s).choose s*2^(2*s) := h3
    _ ≤ (3*s+1)*(3*s).choose s*((2*s+1)*(2*s).choose s) :=
      Nat.mul_le_mul_left _ h2
    _ = _ := by ring

theorem partitionCap_le_poly_mul_group (r s : ℕ) :
    2 ^ (2*r) * 3 ^ (3*s) ≤
      (2*r+1)*(3*s+1)*(2*s+1)*
        ((2*r).choose r * (3*s).choose s * (2*s).choose s) := by
  have h := Nat.mul_le_mul (groupSize_lower r) (three_pow_le_balanced_partitions s)
  simpa [groupSize, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end ThreeSum.TernaryCoverPartitionLower
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


