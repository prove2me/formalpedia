-- Prove2me | solution 2 for YMStringTension.two_mul_d_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:50:37.509842+00:00
-- url     : https://prove2.me/submissions/0a4a453c-fc61-49ad-8125-7499b76f975a

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (d : Nat) (hd : d >= 2) : (2 * d) % (2 * d - 1) = 1 := by
  have hlt : 1 < 2 * d - 1 := by omega
  have h1 : (2 * d) % (2 * d - 1) = (1 + (2 * d - 1)) % (2 * d - 1) := by
    have heq : 2 * d = 1 + (2 * d - 1) := by omega
    exact congrArg (fun x => x % (2 * d - 1)) heq
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
