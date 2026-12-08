-- Prove2me | solution 1 for HirschMoveCore.lipschitz_walk_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:20:59.47018+00:00
-- url     : https://prove2.me/submissions/223832c9-3060-4228-adb3-f34c2ac20991

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem solution {V : Type} (Step : V → V → Prop) (pi : V → Int)
    (hlip : ∀ a b, Step a b → -1 ≤ pi b - pi a ∧ pi b - pi a ≤ 1)
    {u w : V} {k : Nat} (hw : Walk Step u w k) :
    pi w - pi u ≤ (k : Int) ∧ pi u - pi w ≤ (k : Int) := by
  induction hw with
  | nil _ => omega
  | cons hs _ ih =>
    have hstep := hlip _ _ hs
    omega
