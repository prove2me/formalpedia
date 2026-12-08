-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_sub
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:04.152884+00:00
-- url     : https://prove2.me/submissions/5777d32a-bd3e-425b-9845-14be9c5b2eef

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
open NumberField

theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x y : E) : IsCMField.complexConj E (x - y) = IsCMField.complexConj E x - IsCMField.complexConj E y := by
  exact map_sub (IsCMField.complexConj E) x y

#print axioms solution
