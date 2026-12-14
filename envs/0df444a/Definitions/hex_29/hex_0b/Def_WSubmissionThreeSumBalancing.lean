-- Prove2me | Definitions.hex_29.hex_0b.Def_WSubmissionThreeSumBalancing
-- name    : WSubmissionThreeSumBalancing
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:29:29.804254+00:00
-- url     : https://prove2.me/theorems/290bf1f0-50d0-54ab-a303-c999e8cce22b
-- title:
--   W module Submission.ThreeSum.Balancing
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # An exact global offset chosen by a cyclic correlation -/

namespace ThreeSum.Balancing

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

def correlation (F H : G → ℕ) (d : G) : ℕ := ∑ k, F k * H (k - d)

theorem sum_correlation (F H : G → ℕ) :
    (∑ d, correlation F H d) = (∑ k, F k) * (∑ k, H k) := by
  unfold correlation
  rw [sum_comm]
  simp only [← mul_sum]
  have hshift (k : G) : (∑ d, H (k - d)) = ∑ d, H d := by
    exact Equiv.sum_comp (Equiv.subLeft k) H
  simp_rw [hshift]
  exact (sum_mul ..).symm

/-- The mean is exact for every table, with no hash-uniformity assumption. -/
theorem exists_balanced_offset (F H : G → ℕ) :
    ∃ d, Fintype.card G * correlation F H d ≤ (∑ k, F k) * (∑ k, H k) := by
  by_contra! h
  have hs : (∑ _d : G, (∑ k, F k) * (∑ k, H k)) <
      ∑ d, Fintype.card G * correlation F H d := by
    exact sum_lt_sum_of_nonempty (by simp) (by simpa using h)
  simp only [sum_const, nsmul_eq_mul, card_univ, ← mul_sum, sum_correlation] at hs
  exact (lt_irrefl _ hs)

/-- An actual finite minimum search, using the supplied order for ties. -/
def chooseOffset [Inhabited G] (keys : List G) (F H : G → ℕ) : G :=
  (keys.argmin (correlation F H)).getD default

theorem chooseOffset_le [Inhabited G] (keys : List G) (F H : G → ℕ)
    {d : G} (hd : d ∈ keys) :
    correlation F H (chooseOffset keys F H) ≤ correlation F H d := by
  unfold chooseOffset
  cases h : keys.argmin (correlation F H) with
  | none => have := List.argmin_eq_none.mp h; simp_all
  | some v =>
    simp only [Option.getD_some]
    exact List.le_of_mem_argmin (f := correlation F H) hd
      (by simpa only [Option.mem_def] using h)

theorem chooseOffset_balanced [Inhabited G] (keys : List G) (hall : ∀ d, d ∈ keys)
    (F H : G → ℕ) :
    Fintype.card G * correlation F H (chooseOffset keys F H) ≤
      (∑ k, F k) * (∑ k, H k) := by
  obtain ⟨d, hd⟩ := exists_balanced_offset F H
  exact (Nat.mul_le_mul_left _ (chooseOffset_le keys F H (hall d))).trans hd

end ThreeSum.Balancing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


