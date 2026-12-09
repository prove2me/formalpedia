-- Prove2me | solution 1 for YangMillsClassGapCore.sumFin_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:32:47.765624+00:00
-- url     : https://prove2.me/submissions/8363906b-09ec-4218-865c-36bf13e9b5c3

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, c, _ => by simp [sumFin]
  | n + 1, c, f => by
      simp only [sumFin]
      rw [solution n c (fun i => f i.castSucc), Int.mul_add]
