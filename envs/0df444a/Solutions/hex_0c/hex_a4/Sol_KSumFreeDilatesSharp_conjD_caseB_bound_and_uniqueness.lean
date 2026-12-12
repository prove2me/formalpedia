-- Prove2me | solution 1 for KSumFreeDilatesSharp.conjD_caseB_bound_and_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:22:54.142171+00:00
-- url     : https://prove2.me/submissions/df5901b0-701c-48ea-af95-f5d749f941f9

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution (D aP bP aN bN : Int)
    (haP : D ≤ 3 * aP + aN)
    (haN : D ≤ 3 * aN + aP)
    (hbP : 9 * bP ≤ 2 * D + 3 * aP)
    (hbN : 9 * bN ≤ 2 * D + 3 * aN) :
    9 * ((bP - aP) + (bN - aN)) ≤ D ∧
    (9 * ((bP - aP) + (bN - aN)) = D →
      4 * aP = D ∧ 4 * aN = D ∧ 36 * bP = 11 * D ∧ 36 * bN = 11 * D) := by
  refine ⟨by omega, fun heq => ⟨by omega, by omega, by omega, by omega⟩⟩
