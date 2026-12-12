-- Prove2me | solution 2 for BesselTuranWronskianV3.sum1N_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:14:38.577325+00:00
-- url     : https://prove2.me/submissions/0fc9e25b-5b44-4393-a73b-e3af408d36f9

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (N : Nat) (f g : Nat -> Int) :
    sum1N N (fun k => f k + g k) = sum1N N f + sum1N N g := by
  induction N with
  | zero => rfl
  | succ k ih => simp [sum1N, ih]; omega
