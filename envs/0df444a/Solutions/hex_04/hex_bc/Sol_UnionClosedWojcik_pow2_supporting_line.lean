-- Prove2me | solution 1 for UnionClosedWojcik.pow2_supporting_line
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:10:16.320825+00:00
-- url     : https://prove2.me/submissions/d23819c6-05b6-4c57-8191-a1f639e4432b

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (q d : Nat) :
    2 ^ q + d * 2 ^ q ≤ 2 ^ d + q * 2 ^ q := by
  by_cases h : q ≤ d
  · have hstep : ∀ δ : Nat, 1 + δ ≤ 2 ^ δ := by
      intro δ
      induction δ with
      | zero => simp
      | succ k ih =>
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    have hmul : (1 + (d - q)) * 2 ^ q ≤ 2 ^ (d - q) * 2 ^ q :=
      Nat.mul_le_mul_right (2 ^ q) (hstep (d - q))
    have hpow : 2 ^ (d - q) * 2 ^ q = 2 ^ d := by
      rw [← Nat.pow_add, Nat.sub_add_cancel h]
    rw [hpow, Nat.add_mul, Nat.one_mul] at hmul
    have hsub : (d - q) * 2 ^ q + q * 2 ^ q = d * 2 ^ q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h]
    omega
  · have hlt : d + 1 ≤ q := by omega
    have hmul : (d + 1) * 2 ^ q ≤ q * 2 ^ q := Nat.mul_le_mul_right (2 ^ q) hlt
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (d * 2 ^ q)] at hmul
    exact Nat.le_trans hmul (Nat.le_add_left (q * 2 ^ q) (2 ^ d))
