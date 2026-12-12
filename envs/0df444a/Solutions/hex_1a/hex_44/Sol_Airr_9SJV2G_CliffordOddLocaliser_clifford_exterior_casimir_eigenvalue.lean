-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.clifford_exterior_casimir_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:39:42.955396+00:00
-- url     : https://prove2.me/submissions/72f895ed-71ef-4777-b949-6499c677dd2c

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (d k : Nat) :
    ((d : Int) - (k : Int)) * (-1 : Int) ^ k + (k : Int) * (-1 : Int) ^ (k + 1) =
      (-1 : Int) ^ k * ((d : Int) - 2 * (k : Int)) := by
  have hpow : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by
    rw [Int.pow_succ]
    grind
  rw [hpow]
  grind
