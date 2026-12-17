-- Prove2me | Definitions.hex_e0.hex_81.Def_Sublemma_Rem_mo_462876
-- name    : Sublemma_Rem_mo_462876
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:08.376197+00:00
-- url     : https://prove2.me/theorems/e081e26b-209d-5a0a-9172-20d041719c58
-- title:
--   Helpers for mo:462876
-- statement:
--   Lean definitions for A primitive binary matrix with a zero second eigenvalue.
--
--   Source: https://mathoverflow.net/questions/462876
-- source:
--   https://mathoverflow.net/questions/462876

import Mathlib

set_option autoImplicit false

namespace Problem

def A : Matrix (Fin 2) (Fin 2) ℚ := !![1,1;1,1]

end Problem


