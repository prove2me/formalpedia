-- Prove2me | solution 2 for AbelianRamsey.mirror_nonOneBalanced
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:25:20.31123+00:00
-- url     : https://prove2.me/submissions/2a8ac664-fe6d-4a49-9dca-1ef5efd12926

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (h p : Nat) (hh : 2 ≤ h) (hp1 : 1 ≤ p) :
    blockWt (mirrorS h p) 0 h = p - 1 ∧ blockWt (mirrorS h p) h h = p + 1 := by
  unfold blockWt mirrorS
  have h0m : 0 % (2 * h) ≠ h := by rw [Nat.zero_mod]; omega
  have hhm : h % (2 * h) = h := Nat.mod_eq_of_lt (by omega)
  have h2m : (h + h) % (2 * h) ≠ h := by
    have : (h + h) % (2 * h) = 0 := by
      rw [show h + h = 2 * h by omega, Nat.mod_self]
    omega
  have hhp : h * p / h = p := Nat.mul_div_cancel_left p (by omega)
  have h2hp : (h + h) * p / h = 2 * p := by
    have hmul : (h + h) * p = h * (2 * p) := by
      rw [Nat.add_mul, Nat.mul_comm h (2 * p), show 2 * p = p + p by omega, Nat.add_mul, Nat.mul_comm p h]
    rw [hmul]; exact Nat.mul_div_cancel_left (2 * p) (by omega)
  simp only [Nat.zero_add, Nat.zero_mul, Nat.zero_div, h0m, hhm, h2m, ite_true, ite_false, hhp, h2hp]
  omega
