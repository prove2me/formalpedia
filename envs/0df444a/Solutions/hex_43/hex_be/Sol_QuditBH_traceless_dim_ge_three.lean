-- Prove2me | solution 1 for QuditBH.traceless_dim_ge_three
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:19.913451+00:00
-- url     : https://prove2.me/submissions/b1e11f52-7103-4384-ac2d-e5c56f36d2c6

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K : Nat) (hK : 2 <= K) : 3 <= K * K - 1 := by
  have : 2 * 2 ≤ K * K := Nat.mul_le_mul hK hK
  omega
