-- Prove2me | solution 1 for LrsStructureRecovery.T05_gabidulin_specialization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:11:40.77969+00:00
-- url     : https://prove2.me/submissions/9b0d8209-b009-4e3b-9ccc-a9084d6c3ab4

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open LrsStructureRecovery

theorem solution (k t : Nat) :
    1 * k + 1 * (t - 1 + 1) = k + t ∨ t = 0 := by
  by_cases h : t = 0
  · exact Or.inr h
  · left; omega
