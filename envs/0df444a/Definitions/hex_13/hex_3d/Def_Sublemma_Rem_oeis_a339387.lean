-- Prove2me | Definitions.hex_13.hex_3d.Def_Sublemma_Rem_oeis_a339387
-- name    : Sublemma_Rem_oeis_a339387
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:50.994038+00:00
-- url     : https://prove2.me/theorems/133d4818-00bb-533d-8c24-0a7e317f2eeb
-- title:
--   Helpers for oeis:a339387
-- statement:
--   Lean definitions for Equality of two modular divisor sums forces squarefreeness.
--
--   Source: https://oeis.org/A339387 and https://oeis.org/A339384
-- source:
--   https://oeis.org/A339387 and https://oeis.org/A339384

import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false

namespace Problem

/-- The common integer whose residues occur in both sequences. -/
def quotient (n k : ℕ) : ℕ := n.lcm k / n.gcd k

/-- A339387 uses the modulus k for the kth term. -/
def varying (n : ℕ) : ℕ := ∑ k ∈ Finset.Ico 1 (n + 1), quotient n k % k

/-- A339384 uses the fixed modulus n throughout. -/
def fixed (n : ℕ) : ℕ := ∑ k ∈ Finset.Ico 1 (n + 1), quotient n k % n

end Problem


