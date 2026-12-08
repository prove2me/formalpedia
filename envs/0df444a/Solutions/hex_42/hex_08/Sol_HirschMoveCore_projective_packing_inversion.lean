-- Prove2me | solution 1 for HirschMoveCore.projective_packing_inversion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:21:16.202887+00:00
-- url     : https://prove2.me/submissions/d8ab7c07-648f-4883-a0aa-5d63e77807e5

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem solution (h s x : Int) (hh : 0 < h) (hs : 0 < 1 + s) :
    ((1 + s) * h - h * s = h) ∧
    (0 < (1 + s) * h) ∧
    ((h * x) * (1 + s) = x * ((1 + s) * h)) := by
  refine ⟨?_, Int.mul_pos hs hh, ?_⟩
  · rw [Int.add_mul, Int.one_mul, Int.mul_comm s h]; omega
  · calc (h * x) * (1 + s) = (x * h) * (1 + s) := by rw [Int.mul_comm h x]
      _ = x * (h * (1 + s)) := Int.mul_assoc x h (1 + s)
      _ = x * ((1 + s) * h) := by rw [Int.mul_comm h (1 + s)]
