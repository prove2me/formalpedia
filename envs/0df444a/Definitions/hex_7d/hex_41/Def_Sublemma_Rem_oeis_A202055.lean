-- Prove2me | Definitions.hex_7d.hex_41.Def_Sublemma_Rem_oeis_A202055
-- name    : Sublemma_Rem_oeis_A202055
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:07.598111+00:00
-- url     : https://prove2.me/theorems/7d41cf5d-0511-5eeb-aa56-04f6963ed726
-- title:
--   Helpers for oeis:A202055
-- statement:
--   Lean definitions for OEIS A202055.
--
--   Source: https://oeis.org/A202055
-- source:
--   https://oeis.org/A202055

import Mathlib

set_option autoImplicit false

namespace Problem

def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 100
  | 2 => 476425
  | 3 => 800
  | 4 => 46823500
  | 5 => 152945
  | 6 => 1304261335
  | 7 => 128375
  | 8 => 17793340084
  | _ => 0

end Problem


