-- Prove2me | solution 2 for Airr_9CEV3D.binom_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:53:49.79308+00:00
-- url     : https://prove2.me/submissions/982bf285-1057-4266-af7e-ee4b6710d27c

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => simp [binom]
  | succ n ih =>
    show binom n 0 + binom n 1 = n + 1
    rw [ih]; simp [binom]; omega
