-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_one
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:19:41.866341+00:00
-- url     : https://prove2.me/submissions/242a6241-7da3-4bbb-8c43-dbf860050202

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
open NumberField

-- The target's cc is definitionally IsCMField.complexConj.
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] :
    IsCMField.complexConj E (1 : E) = 1 := by
  exact map_one (IsCMField.complexConj E)
