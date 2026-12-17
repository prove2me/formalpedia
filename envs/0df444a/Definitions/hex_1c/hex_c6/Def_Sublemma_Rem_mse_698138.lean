-- Prove2me | Definitions.hex_1c.hex_c6.Def_Sublemma_Rem_mse_698138
-- name    : Sublemma_Rem_mse_698138
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:56:29.477504+00:00
-- url     : https://prove2.me/theorems/1cc6acac-4181-5bdb-9325-0afc80abd58f
-- title:
--   Helpers for mse:698138
-- statement:
--   Lean definitions for Factor criterion for a twin prime pair.
--
--   Source: https://math.stackexchange.com/questions/698138
-- source:
--   https://math.stackexchange.com/questions/698138

import Mathlib

set_option autoImplicit false

namespace Problem

def excluded (k : ℤ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
    (k = 6*a*b+a+b ∨ k = 6*a*b-a-b ∨ k = 6*a*b+a-b ∨ k = 6*a*b-a+b)

end Problem


