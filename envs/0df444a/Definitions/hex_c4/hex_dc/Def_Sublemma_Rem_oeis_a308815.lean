-- Prove2me | Definitions.hex_c4.hex_dc.Def_Sublemma_Rem_oeis_a308815
-- name    : Sublemma_Rem_oeis_a308815
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:25.822836+00:00
-- url     : https://prove2.me/theorems/c4dc3d13-b896-5346-88cf-8d6ff3ae94b4
-- title:
--   Helpers for oeis:a308815
-- statement:
--   Lean definitions for A308815: `16^n * Sum_{i=0..n} (-2)^i * binomial(n, i) * Catalan(2n-i)`.
--
--   Source: https://oeis.org/A308815 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A308815 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A308815 (with the sign that matches the OEIS data):
`a(n) = 16^n * ∑_{i=0..n} (-2)^i * C(n,i) * Catalan(2n-i)`. -/
def a (n : ℕ) : ℤ :=
  16 ^ n * ∑ i ∈ Finset.range (n + 1), (-2 : ℤ) ^ i * (n.choose i : ℤ) * (catalan (2 * n - i) : ℤ)

end Problem


