-- Prove2me | solution 1 for PauliWeylQuantumRicci.one_local_n_qudit_cmlsi_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:16:34.159571+00:00
-- url     : https://prove2.me/submissions/4f4cfc32-1abd-45b6-bd76-9c98929b0cc7

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (q : Nat) (hq : q ≥ 2) :
    let a1 := q * q - 2
    4 + a1 = q * q + 2 ∧ q * q + 2 ≥ 6 := by
  dsimp only
  have hq2 : q * q ≥ 4 := Nat.mul_le_mul hq hq
  omega
