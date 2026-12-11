-- Prove2me | solution 1 for QuantumKExtendibility.supermultiplicativity_gap_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:30:36.809139+00:00
-- url     : https://prove2.me/submissions/a7314f7d-c298-4783-a944-f4d7c6766fce

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution
    (k P0 D1 Q0 D2 : Int) (hk : 2 ≤ k) (hp : P0 < D1) (hq : Q0 < D2) :
    0 < (k - 1) * (D1 - P0) * (D2 - Q0) := by
  have h1 : 0 < (k - 1) * (D1 - P0) := Int.mul_pos (by omega) (by omega)
  exact Int.mul_pos h1 (by omega)
