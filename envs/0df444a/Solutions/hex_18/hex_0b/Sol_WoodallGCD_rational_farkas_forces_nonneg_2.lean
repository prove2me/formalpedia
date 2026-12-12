-- Prove2me | solution 2 for WoodallGCD.rational_farkas_forces_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:55:00.411597+00:00
-- url     : https://prove2.me/submissions/8744796c-500d-41e8-a348-467563c9ead1

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (D L phi : Int) (hD : D > 0) (hL : L > -D)
    (hcert : D * phi ≥ L) : phi ≥ 0 := by
  by_cases ht : phi ≥ 0
  · exact ht
  · have : phi ≤ -1 := by omega
    have : D * phi ≤ D * (-1) := Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
