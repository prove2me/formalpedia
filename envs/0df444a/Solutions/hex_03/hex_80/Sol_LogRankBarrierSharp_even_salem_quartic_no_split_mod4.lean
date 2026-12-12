-- Prove2me | solution 1 for LogRankBarrierSharp.even_salem_quartic_no_split_mod4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:01:05.695134+00:00
-- url     : https://prove2.me/submissions/d4289496-9d74-46bc-9df1-3955537da0cc

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (a b c d : Int)
    (h6 : 2 * b - a * a = -1)
    (h4 : 2 * d + b * b - 2 * a * c = -1)
    (h2 : 2 * b * d - c * c = -1)
    (h0 : d * d = 1) : False := by
  have hd : d = 1 ∨ d = -1 := by
    have h1 : (d - 1) * (d + 1) = 0 := by
      have : (d - 1) * (d + 1) = d * d - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
        omega
      omega
    cases Int.mul_eq_zero.mp h1 with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega)
  have ha_mod4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb_mod4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have hc_mod4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  have haa := Int.mul_emod a a 4
  have hbb := Int.mul_emod b b 4
  have hcc := Int.mul_emod c c 4
  have hac := Int.mul_emod a c 4
  have ha_odd4 : a % 4 = 1 ∨ a % 4 = 3 := by
    rcases ha_mod4 with h | h | h | h <;> rw [h] at haa <;> omega
  have hb_even4 : b % 4 = 0 ∨ b % 4 = 2 := by
    rcases ha_odd4 with h | h <;> rw [h] at haa <;> omega
  have hc_odd4 : c % 4 = 1 ∨ c % 4 = 3 := by
    rcases hd with rfl | rfl <;> rcases hb_even4 with hb | hb <;> rcases hc_mod4 with hc | hc | hc | hc <;> rw [hc] at hcc <;> omega
  have h2ac : 2 * a * c = 2 * (a * c) := Int.mul_assoc 2 a c
  rw [h2ac] at h4
  rcases hd with rfl | rfl <;>
    rcases ha_odd4 with ha | ha <;>
    rcases hb_even4 with hb | hb <;>
    rcases hc_odd4 with hc | hc <;>
    (rw [ha, hc] at hac; rw [hb] at hbb; omega)
