-- Prove2me | Definitions.hex_3b.hex_47.Def_Sublemma_Rem_mo_426829
-- name    : Sublemma_Rem_mo_426829
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:48.819431+00:00
-- url     : https://prove2.me/theorems/3b475f2c-9178-527d-9cb5-e698a24a08d8
-- title:
--   Helpers for mo:426829
-- statement:
--   Lean definitions for Sublemma.MO.mo_426829.
--
--   Source: https://mathoverflow.net/questions/426829
-- source:
--   https://mathoverflow.net/questions/426829

import Mathlib

set_option autoImplicit false

namespace Problem

def fStar {A B : Type*} (f : A → B) (S : Set A) : Set B :=
  {b | ∀ a, f a = b → a ∈ S}

end Problem


