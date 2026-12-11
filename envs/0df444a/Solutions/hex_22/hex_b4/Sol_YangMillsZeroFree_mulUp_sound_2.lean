-- Prove2me | solution 2 for YangMillsZeroFree.mulUp_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:59:09.649344+00:00
-- url     : https://prove2.me/submissions/a0234eee-4678-4178-b9d1-65ec567fdc2a

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (a b : Nat) : a * b ≤ mulUp a b * S := by
  unfold mulUp
  have hS : 0 < S := by decide
  have hmod := Nat.div_add_mod (a * b + S - 1) S
  have hlt := Nat.mod_lt (a * b + S - 1) hS
  rw [Nat.mul_comm S] at hmod
  omega
