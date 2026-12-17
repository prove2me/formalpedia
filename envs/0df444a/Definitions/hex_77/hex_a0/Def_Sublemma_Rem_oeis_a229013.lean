-- Prove2me | Definitions.hex_77.hex_a0.Def_Sublemma_Rem_oeis_a229013
-- name    : Sublemma_Rem_oeis_a229013
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:59.278061+00:00
-- url     : https://prove2.me/theorems/77a0e198-f25f-5023-9991-5c0a5fc470ca
-- title:
--   Helpers for oeis:a229013
-- statement:
--   Lean definitions for A229013: Number of arrays of median of three adjacent elements of some length-5 0..n array, with no adjacent equal el....
--
--   Source: https://oeis.org/A229013 (OEIS Foundation, CC BY-SA 4.0)
-- source:
--   https://oeis.org/A229013 (OEIS Foundation, CC BY-SA 4.0)

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- The median of three natural numbers. -/
def med3 (a b c : ℕ) : ℕ := max (min a b) (min (max a b) c)

/-- No two adjacent elements of the array are equal. -/
def NoAdjEq {n : ℕ} (x : Fin 5 → Fin (n + 1)) : Prop :=
  ∀ i : Fin 4, x i.castSucc ≠ x i.succ

instance {n : ℕ} (x : Fin 5 → Fin (n + 1)) : Decidable (NoAdjEq x) := by
  unfold NoAdjEq; infer_instance

/-- The array of medians of three adjacent elements, as a triple. -/
def medians {n : ℕ} (x : Fin 5 → Fin (n + 1)) : ℕ × ℕ × ℕ :=
  (med3 (x 0) (x 1) (x 2), med3 (x 1) (x 2) (x 3), med3 (x 2) (x 3) (x 4))

/-- A229013(n): the number of distinct arrays of medians of three adjacent elements of length-5
0..n arrays with no adjacent equal elements. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ.filter (fun x : Fin 5 → Fin (n + 1) => NoAdjEq x)).image medians).card

end Problem


