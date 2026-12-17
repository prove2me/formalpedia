-- Prove2me | Definitions.hex_d3.hex_df.Def_Sublemma_Rem_oeis_a125468
-- name    : Sublemma_Rem_oeis_a125468
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:32.008027+00:00
-- url     : https://prove2.me/theorems/d3dfe31b-ee9b-53ba-8d05-37e007244ce0
-- title:
--   Helpers for oeis:a125468
-- statement:
--   Lean definitions for A125468: Number of base 11 circular n-digit numbers with adjacent digits differing by 9 or less..
--
--   Source: https://oeis.org/A125468
-- source:
--   https://oeis.org/A125468

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- Two base-11 digits differ by at most 9. -/
def adjOk (x y : Fin 11) : Prop :=
  ((x : ℤ) - (y : ℤ)).natAbs ≤ 9

instance (x y : Fin 11) : Decidable (adjOk x y) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- A circular word of length `n` over `Fin 11` has all circularly adjacent digits differing
by at most 9. -/
def isValid (n : ℕ) (w : Fin n → Fin 11) : Prop :=
  ∀ i : Fin n, adjOk (w i) (w ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

instance (n : ℕ) (w : Fin n → Fin 11) : Decidable (isValid n w) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- A125468: the number of base 11 circular n-digit numbers with adjacent digits differing
by 9 or less. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (isValid n)).card

end Problem


