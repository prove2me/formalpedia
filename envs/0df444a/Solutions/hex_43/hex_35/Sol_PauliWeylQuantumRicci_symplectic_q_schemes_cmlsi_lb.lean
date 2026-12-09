-- Prove2me | solution 1 for PauliWeylQuantumRicci.symplectic_q_schemes_cmlsi_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:16:45.353935+00:00
-- url     : https://prove2.me/submissions/e654426c-ae26-4718-90d2-95d415356efb

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (a1 : Nat) :
    4 + a1 ≥ 4 ∧ 2 * (4 + a1) = 8 + 2 * a1 := by
  omega
