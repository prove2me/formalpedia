-- Prove2me | solution 2 for LrsStructureRecovery.iterFrob_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:12:49.782594+00:00
-- url     : https://prove2.me/submissions/5c75d5ab-3845-4fd8-b859-4c102b84708c

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (f : Int → Int) (i j : Nat) (x : Int) :
    iterFrob f (i + j) x = iterFrob f i (iterFrob f j x) := by
  induction i with
  | zero => simp [iterFrob]
  | succ i ih =>
    have hsucc : i + 1 + j = (i + j) + 1 := by omega
    rw [hsucc, iterFrob, ih, iterFrob]
