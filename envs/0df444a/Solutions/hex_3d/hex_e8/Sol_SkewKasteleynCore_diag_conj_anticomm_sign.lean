-- Prove2me | solution 1 for SkewKasteleynCore.diag_conj_anticomm_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:09:00.760801+00:00
-- url     : https://prove2.me/submissions/ef5d72b7-3e00-4392-9eca-e85c5b836ad2

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (k r c : Nat) (hr : r < 2 * k) (hc : c < 2 * k) :
    (r + (2 * k - 1 - r) * (2 * k - 1 - c)) % 2 = (1 + c + r * c) % 2 := by
  have hrp : (2 * k - 1 - r) % 2 = (1 + r) % 2 := by omega
  have hcp : (2 * k - 1 - c) % 2 = (1 + c) % 2 := by omega
  have hmul : ((2 * k - 1 - r) * (2 * k - 1 - c)) % 2 = ((1 + r) * (1 + c)) % 2 := by
    rw [Nat.mul_mod, hrp, hcp, ← Nat.mul_mod]
  have hexp : (1 + r) * (1 + c) = 1 + r + c + r * c := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [Nat.add_mod, hmul, hexp, ← Nat.add_mod]
  omega
