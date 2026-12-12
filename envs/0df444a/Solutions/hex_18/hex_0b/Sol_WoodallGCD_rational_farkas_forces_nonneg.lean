-- Prove2me | solution 1 for WoodallGCD.rational_farkas_forces_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:52:42.884517+00:00
-- url     : https://prove2.me/submissions/997b7fcc-8602-46c9-860c-db727f3209e0

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (D L phi : Int) (hD : D > 0) (hL : L > -D)
    (hcert : D * phi ≥ L) : phi ≥ 0 := by
  by_cases hp : phi ≥ 0
  · exact hp
  · have hle : phi ≤ -1 := by omega
    have hmul : D * phi ≤ D * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega
