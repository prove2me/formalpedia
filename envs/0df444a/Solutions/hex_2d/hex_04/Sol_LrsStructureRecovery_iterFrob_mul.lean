-- Prove2me | solution 1 for LrsStructureRecovery.iterFrob_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:11:45.076301+00:00
-- url     : https://prove2.me/submissions/cfbc9308-4911-42a5-93e2-8a2dab9f2214

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open LrsStructureRecovery

theorem solution (f : Int → Int) (hmul : ∀ x y, f (x * y) = f x * f y) (i : Nat) (x y : Int) :
    iterFrob f i (x * y) = iterFrob f i x * iterFrob f i y := by
  induction i with
  | zero => rfl
  | succ n ih => simp only [iterFrob, ih, hmul]
