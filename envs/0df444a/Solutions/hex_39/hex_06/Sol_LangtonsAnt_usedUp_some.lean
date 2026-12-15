-- Prove2me | solution 1 for LangtonsAnt.usedUp_some
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:01.810132+00:00
-- url     : https://prove2.me/submissions/b45572e6-96ef-43d4-b05d-c3354e03ad8c

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies

open LangtonsAnt in
theorem solution {o : Option (List Int)} (h : usedUp o = true) : o = some [] := by
  cases o with
  | none => simp [usedUp] at h
  | some l =>
    cases l with
    | nil => rfl
    | cons x xs => simp [usedUp] at h
