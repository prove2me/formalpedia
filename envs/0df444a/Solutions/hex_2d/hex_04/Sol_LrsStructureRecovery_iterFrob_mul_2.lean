-- Prove2me | solution 2 for LrsStructureRecovery.iterFrob_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:13:06.39559+00:00
-- url     : https://prove2.me/submissions/9dee35f9-9c58-4cd7-a2ba-cfeff2c5d1a2

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (f : Int → Int) (hmul : ∀ x y, f (x * y) = f x * f y) (i : Nat) (x y : Int) :
    iterFrob f i (x * y) = iterFrob f i x * iterFrob f i y := by
  induction i with
  | zero => rfl
  | succ i ih => simp [iterFrob, ih, hmul]
