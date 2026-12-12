-- Prove2me | solution 1 for HarmonicFrameUncertainty.rearrangement_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:41:15.908073+00:00
-- url     : https://prove2.me/submissions/31e494e8-cd02-4233-8738-dd16db5331e8

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (x1 y1 x2 y2 : Nat) (h1 : y1 ≤ x1) (h2 : y2 ≤ x2) :
    x1 * y2 + y1 * x2 ≤ x1 * x2 + y1 * y2 := by
  have hx1 : x1 = y1 + (x1 - y1) := (Nat.add_sub_of_le h1).symm
  have hx2 : x2 = y2 + (x2 - y2) := (Nat.add_sub_of_le h2).symm
  rw [hx1, hx2]
  simp only [Nat.add_mul, Nat.mul_add]
  omega
