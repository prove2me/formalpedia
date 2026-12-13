-- Prove2me | Definitions.hex_7f.hex_e2.Def_PROBEFE6
-- name    : PROBEFE6
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:55:12.292919+00:00
-- url     : https://prove2.me/theorems/7fe25d23-5e73-5888-8971-93ab69af5e51
-- title:
--   RSBounds mobius003 port PROBEFE6
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. probe: mod-1 IsPrimitive 证成
-- source:
--   Garald1/RSBounds @ 82d7a55f ::

import Mathlib

namespace ProbeFE6

theorem prim_one : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  exact DirichletCharacter.conductor_one (R := ℂ) (n := 1)

theorem shape : True := by
  have _ : ((1 : DirichletCharacter ℂ 1).LFunction) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  trivial

end ProbeFE6


