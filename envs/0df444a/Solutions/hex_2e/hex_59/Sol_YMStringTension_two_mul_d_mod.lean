-- Prove2me | solution 1 for YMStringTension.two_mul_d_mod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:47:18.239664+00:00
-- url     : https://prove2.me/submissions/a9c32333-289d-4224-9269-e85142ffd756

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (d : Nat) (hd : d >= 2) : (2 * d) % (2 * d - 1) = 1 := by
  have h1 : 1 < 2 * d - 1 := by omega
  have h : 2 * d = 1 + (2 * d - 1) * 1 := by omega
  calc (2 * d) % (2 * d - 1) = (1 + (2 * d - 1) * 1) % (2 * d - 1) := by rw [← h]
    _ = 1 % (2 * d - 1) := Nat.add_mul_mod_self_left _ _ _
    _ = 1 := Nat.mod_eq_of_lt h1
