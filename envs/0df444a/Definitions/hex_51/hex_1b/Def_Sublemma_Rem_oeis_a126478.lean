-- Prove2me | Definitions.hex_51.hex_1b.Def_Sublemma_Rem_oeis_a126478
-- name    : Sublemma_Rem_oeis_a126478
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:34.434908+00:00
-- url     : https://prove2.me/theorems/511bb0d1-9312-5bd4-a8be-e8297a5f055b
-- title:
--   Helpers for oeis:a126478
-- statement:
--   Lean definitions for A126478: Number of base 10 n-digit numbers with adjacent digits differing by three or less.
--
--   Source: https://oeis.org/A126478
-- source:
--   https://oeis.org/A126478

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- Two digits differ by three or less. -/
def close (d e : Fin 10) : Prop := (d : ℕ) ≤ (e : ℕ) + 3 ∧ (e : ℕ) ≤ (d : ℕ) + 3

instance (d e : Fin 10) : Decidable (close d e) := by
  unfold close
  infer_instance

/-- A126478: the number of words of length `n` over the digits `0..9` in which adjacent digits
differ by three or less. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 10 =>
    ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → close (x i) (x j))).card

end Problem


