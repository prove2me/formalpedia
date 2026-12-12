-- Prove2me | solution 1 for BesselTuranWronskianV3.sum1N_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:13:50.658966+00:00
-- url     : https://prove2.me/submissions/caf46fe3-5ac3-462e-b59b-d4aa5f9c6334

import Mathlib
import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3
theorem solution (N : Nat) (f g : Nat -> Int) :
    sum1N N (fun k => f k + g k) = sum1N N f + sum1N N g := by
  induction N with
  | zero => simp [sum1N]
  | succ n ih => simp only [sum1N, ih]; ring
