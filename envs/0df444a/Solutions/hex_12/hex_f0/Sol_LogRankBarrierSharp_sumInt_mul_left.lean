-- Prove2me | solution 1 for LogRankBarrierSharp.sumInt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:57:56.182645+00:00
-- url     : https://prove2.me/submissions/ae9a0134-8118-4edd-892f-170357f0554f

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (c : Int) (f : Nat → Int) : ∀ n : Nat,
    c * sumInt n f = sumInt n (fun i => c * f i) := by
  intro n
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, Int.mul_add, ih]
