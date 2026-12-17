-- Prove2me | Definitions.hex_24.hex_cb.Def_Sublemma_Rem_oeis_a389343
-- name    : Sublemma_Rem_oeis_a389343
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:27.465476+00:00
-- url     : https://prove2.me/theorems/24cb76e1-28ba-5f22-80be-6220ef60fd53
-- title:
--   Helpers for oeis:a389343
-- statement:
--   Lean definitions for OEIS A389343.
--
--   Source: https://oeis.org/A389343 (Thomas Hutton)
-- source:
--   https://oeis.org/A389343 (Thomas Hutton)

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

namespace Problem

def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun m : Fin n → Fin 3 → Fin (n + 1) =>
    (∑ j : Fin n, ∑ c : Fin 3, (j.val + 1) * (m j c).val) = n ∧
    (∑ j : Fin n, ∑ c : Fin 3, c.val * (m j c).val) % 3 = 0)).card

end Problem


