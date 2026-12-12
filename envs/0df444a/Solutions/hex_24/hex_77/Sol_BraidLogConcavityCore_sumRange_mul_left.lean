-- Prove2me | solution 1 for BraidLogConcavityCore.sumRange_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:07:15.236831+00:00
-- url     : https://prove2.me/submissions/233854d6-522c-4366-af01-ab9fa51936f6

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (c : Int) (f : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => c * f i) n = c * sumRange f n
  | 0 => by simp [sumRange]
  | n + 1 => by
    unfold sumRange
    rw [solution c f n, Int.mul_add]
