-- Prove2me | solution 2 for QuditBH.traceless_dim_ge_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:59:50.299175+00:00
-- url     : https://prove2.me/submissions/be26cd7b-52f0-4d50-a922-77cecd837eb0

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K : Nat) (hK : 2 <= K) : 3 <= K * K - 1 := by
  have h4 : 4 <= K * K := Nat.mul_le_mul hK hK
  omega
