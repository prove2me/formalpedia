-- Prove2me | Definitions.hex_c3.hex_68.Def_CatalyticNC2_OrderAlg
-- name    : CatalyticNC2_OrderAlg
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:52:44.329966+00:00
-- url     : https://prove2.me/theorems/c368495e-ec10-53fc-80b6-3733ab2a6c7c
-- title:
--   The cyclic orders used by the register program
-- statement:
--   For a slab depth $b$, a matrix word has $2^{b+1}-1$ positions. This file names the system of cyclic orders that the register program uses on sets of these positions: for every set $X$, the concrete listing of $X$ given by the sorted listing or the split listing.
--
--   It is the instance, for the number of positions $2^{b+1}-1\ge1$, of the concrete balanced order.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1, as used on p. 6, Section 3 ("Use the Balanced-Order Lemma to write $X$ as a canonical cyclic list")

import Mathlib
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC

namespace CatalyticNC2

/-- The concrete cyclic orders used by the register program for slab depth `b`:
the listing `ordC` on the `2 ^ (b + 1) - 1` positions of a matrix word. -/
def ordAlg (b : ℕ) : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1) :=
  ordC (2 ^ (b + 1) - 1) (by
    have h : 1 < 2 ^ (b + 1) := Nat.one_lt_two_pow (by omega)
    omega)

end CatalyticNC2


