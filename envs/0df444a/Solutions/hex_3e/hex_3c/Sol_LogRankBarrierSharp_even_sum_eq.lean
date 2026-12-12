-- Prove2me | solution 1 for LogRankBarrierSharp.even_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:59:36.496505+00:00
-- url     : https://prove2.me/submissions/d8fc54a0-c309-4ca1-968a-83cf2ab94e57

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_b1.hex_a1.Thm_LogRankBarrierSharp_quadQuot_of_ge
import Theorems.hex_7b.hex_c4.Thm_LogRankBarrierSharp_quadQuot_step
import Theorems.hex_e4.hex_6a.Thm_LogRankBarrierSharp_sumInt_congr
import Theorems.hex_12.hex_f0.Thm_LogRankBarrierSharp_sumInt_mul_left
import Theorems.hex_d4.hex_a0.Thm_LogRankBarrierSharp_sumInt_shift_head

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (k : Nat) (c : Int) (a : Nat → Int) :
    ∀ t : Nat, t ≤ k →
      a (2 * (k - t)) + c * quadQuot k c a (2 * (k - t)) =
      sumInt (t + 1) (fun j => a (2 * (k - t + j)) * c ^ j) := by
  intro t
  induction t with
  | zero =>
    intro _
    have hq0 : quadQuot k c a (2 * (k - 0)) = 0 := quadQuot_of_ge k c a _ (by omega)
    rw [hq0]
    simp [sumInt]
  | succ s ih =>
    intro hle
    have hlt : 2 * (k - (s + 1)) + 1 < 2 * k := by omega
    rw [quadQuot_step k c a (2 * (k - (s + 1))) hlt]
    have hidx : 2 * (k - (s + 1)) + 2 = 2 * (k - s) := by omega
    rw [hidx, ih (by omega)]
    rw [sumInt_mul_left, sumInt_shift_head _ (s + 1)]
    have hhead : a (2 * (k - (s + 1) + 0)) * c ^ 0 = a (2 * (k - (s + 1))) := by simp
    rw [hhead]
    congr 1
    apply sumInt_congr
    intro j hj
    have h1 : k - s + j = k - (s + 1) + (j + 1) := by omega
    rw [h1, Int.pow_succ]
    have : c * (a (2 * (k - (s + 1) + (j + 1))) * c ^ j) =
           a (2 * (k - (s + 1) + (j + 1))) * (c ^ j * c) := by
      rw [Int.mul_comm c _, Int.mul_assoc]
    exact this
