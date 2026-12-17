-- Prove2me | Definitions.hex_94.hex_30.Def_Sublemma_Rem_mo_466218
-- name    : Sublemma_Rem_mo_466218
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:14.006489+00:00
-- url     : https://prove2.me/theorems/9430e39a-673c-5907-9e77-c72c91e00265
-- title:
--   Helpers for mo:466218
-- statement:
--   Lean definitions for Nonnegative diagonal of the difference between a resolvent and its square.
--
--   Source: https://mathoverflow.net/questions/466218
-- source:
--   https://mathoverflow.net/questions/466218

import Mathlib

set_option autoImplicit false

namespace Problem

open scoped BigOperators

noncomputable def resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := t • (t • 1 - A)⁻¹

end Problem


