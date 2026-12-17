-- Prove2me | Definitions.hex_9e.hex_5a.Def_Sublemma_Rem_mse_3626640
-- name    : Sublemma_Rem_mse_3626640
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:58.384858+00:00
-- url     : https://prove2.me/theorems/9e5ac5e5-de36-55e4-9725-0ae56dc8e1ae
-- title:
--   Helpers for mse:3626640
-- statement:
--   Lean definitions for Five primitive Fermat–Catalan solutions.
--
--   Source: https://math.stackexchange.com/questions/3626640
-- source:
--   https://math.stackexchange.com/questions/3626640

import Mathlib

set_option autoImplicit false

namespace Problem

def IsSolution (a b c m n k : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < m ∧ 0 < n ∧ 0 < k ∧
  Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a ∧
  n * k + m * k + m * n < m * n * k ∧ a ^ m + b ^ n = c ^ k

end Problem


