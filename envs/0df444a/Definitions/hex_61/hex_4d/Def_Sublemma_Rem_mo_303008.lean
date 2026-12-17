-- Prove2me | Definitions.hex_61.hex_4d.Def_Sublemma_Rem_mo_303008
-- name    : Sublemma_Rem_mo_303008
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:58.652591+00:00
-- url     : https://prove2.me/theorems/614da61a-c454-52e1-a9f8-42e45b89489b
-- title:
--   Helpers for mo:303008
-- statement:
--   Lean definitions for Symplecticity of symmetric shear generators.
--
--   Source: https://mathoverflow.net/questions/303008
-- source:
--   https://mathoverflow.net/questions/303008

import Mathlib

set_option autoImplicit false

namespace Problem

def U (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, a, c; 0, 1, c, b; 0, 0, 1, 0; 0, 0, 0, 1]
def J : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

end Problem


