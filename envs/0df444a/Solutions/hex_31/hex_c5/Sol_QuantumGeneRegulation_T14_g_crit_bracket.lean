-- Prove2me | solution 1 for QuantumGeneRegulation.T14_g_crit_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:00:46.32095+00:00
-- url     : https://prove2.me/submissions/d85b5c7f-f0e6-4880-aa5c-3d915a6affac

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution : ((2095 * 2095 - 1000000 : Int) > 3389000) ∧ ((2096 * 2096 - 1000000 : Int) < 3394000) := by norm_num
