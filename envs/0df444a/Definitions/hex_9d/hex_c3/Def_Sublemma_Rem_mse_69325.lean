-- Prove2me | Definitions.hex_9d.hex_c3.Def_Sublemma_Rem_mse_69325
-- name    : Sublemma_Rem_mse_69325
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:56:22.88463+00:00
-- url     : https://prove2.me/theorems/9dc3f6da-e190-56d4-aaff-34f3e1860575
-- title:
--   Helpers for mse:69325
-- statement:
--   Lean definitions for Six days for 25 golfers in quintets.
--
--   Source: https://math.stackexchange.com/questions/69325
-- source:
--   https://math.stackexchange.com/questions/69325

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Golfer := ZMod 5 × ZMod 5

def valid {D : Type*} (g : D → Golfer → ZMod 5) : Prop :=
  (∀ d b, (Finset.univ.filter fun p => g d p = b).card = 5) ∧
  ∀ d e, d ≠ e → ∀ p q, g d p = g d q → g e p = g e q → p = q

end Problem


