-- Prove2me | solution 1 for TreeCoverHarmonicSharp.distortion_3alpha_tight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:11:26.178097+00:00
-- url     : https://prove2.me/submissions/c8bccfed-cccf-43c8-bcd6-83f70a95c0e8

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (α : Nat) (hα : 1 ≤ α) :
    1 ≤ 1 ∧ 1 ≤ α * 1 ∧ 2 ≤ α * 2 ∧ 1 ≤ α * 1 + α * 2 ∧
    α * 1 ≤ α * 1 ∧ α * 2 ≤ α * 2 ∧ α * 1 + α * 2 = 3 * α * 1 := by
  refine ⟨Nat.le_refl 1, ?_, ?_, ?_, Nat.le_refl _, Nat.le_refl _, ?_⟩
  · rw [Nat.mul_one]; exact hα
  · exact Nat.mul_le_mul_right 2 hα
  · rw [Nat.mul_one]; omega
  · rw [Nat.mul_one, Nat.mul_one]
    have e : α + α * 2 = 3 * α := by
      rw [Nat.mul_comm α 2]
      omega
    exact e
