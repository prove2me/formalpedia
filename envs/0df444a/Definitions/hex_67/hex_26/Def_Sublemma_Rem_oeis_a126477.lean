-- Prove2me | Definitions.hex_67.hex_26.Def_Sublemma_Rem_oeis_a126477
-- name    : Sublemma_Rem_oeis_a126477
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:33.397482+00:00
-- url     : https://prove2.me/theorems/6726a6e9-d9fe-51eb-8710-efb3989ebd5a
-- title:
--   Helpers for oeis:a126477
-- statement:
--   Lean definitions for A126477: Number of base 9 n-digit numbers with adjacent digits differing by three or less.
--
--   Source: https://oeis.org/A126477
-- source:
--   https://oeis.org/A126477

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- Two digits differ by three or less. -/
def close (d e : Fin 9) : Prop := (d : ℕ) ≤ (e : ℕ) + 3 ∧ (e : ℕ) ≤ (d : ℕ) + 3

instance (d e : Fin 9) : Decidable (close d e) := by
  unfold close
  infer_instance

/-- A126477: the number of words of length `n` over the digits `0..8` in which adjacent digits
differ by three or less. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 9 =>
    ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → close (x i) (x j))).card

end Problem


