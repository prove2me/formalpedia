-- Prove2me | solution 1 for RechtReHigherDegrees.cycle33_master_bundle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:31:04.594644+00:00
-- url     : https://prove2.me/submissions/6f74a296-5249-475a-95bf-46aed1bc4c94

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (m_lo m_hi n : Int) (hlo : m_lo ≥ 5) (hhi : m_hi ≥ 20) :
    (22 : Int) * 22 < 2 * 7 * 7 * m_lo ∧
    2 * (22 : Int) * 22 < 7 * 7 * m_hi ∧
    transferNum 6 7 9 4 < -transferDen 6 7 4 ∧
    transferNum 7 10 5 2 < -transferDen 7 10 2 ∧
    transferNum 20 20 11 4 > transferDen 20 20 4 ∧
    (n - 1) * (n * (n + 2) - 2 * (3 * n - 2)) + (n - 2) * ((3 * n - 2) - n) = n * (n - 1) * (n - 2) := by
  refine ⟨by omega, by omega, by decide, by decide, by decide, by ring⟩
