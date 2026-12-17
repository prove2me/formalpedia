-- Prove2me | Definitions.hex_01.hex_69.Def_Sublemma_Rem_mo_291080
-- name    : Sublemma_Rem_mo_291080
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:58.916032+00:00
-- url     : https://prove2.me/theorems/01695ab1-5394-505f-8e66-264178e9c348
-- title:
--   Helpers for mo:291080
-- statement:
--   Lean definitions for A representation function that is not multiplicative.
--
--   Source: https://mathoverflow.net/questions/291080
-- source:
--   https://mathoverflow.net/questions/291080

import Mathlib

set_option autoImplicit false

namespace Problem

def r (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1+p.2=n)).card

end Problem


