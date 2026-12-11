-- Prove2me | solution 1 for LrsStructureRecovery.iterFrob_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:11:46.081325+00:00
-- url     : https://prove2.me/submissions/d4f2c183-9c44-446a-af68-2965e635a278

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open LrsStructureRecovery

theorem solution (f : Int → Int) (i j : Nat) (x : Int) :
    iterFrob f (i + j) x = iterFrob f i (iterFrob f j x) := by
  induction i with
  | zero => simp [iterFrob]
  | succ n ih =>
    rw [Nat.succ_add]; simp only [iterFrob, ih]
