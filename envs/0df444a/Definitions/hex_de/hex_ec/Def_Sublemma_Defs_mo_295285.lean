-- Prove2me | Definitions.hex_de.hex_ec.Def_Sublemma_Defs_mo_295285
-- name    : Sublemma_Defs_mo_295285
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:23.050485+00:00
-- url     : https://prove2.me/theorems/deec78a3-4f98-5e82-a306-cbdf3889ab78
-- title:
--   Definitions for Orbit counts for factorizations in S₅
-- statement:
--   Supporting definitions for Orbit counts for factorizations in S₅.
-- source:
--   https://mathoverflow.net/questions/295285

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Sublemma.Defs.mo_295285
open Equiv

def step (a b : Perm (Fin 5)) (S : Finset (Fin 5)) : Finset (Fin 5) :=
  S ∪ S.image a ∪ S.image b

def reach (a b : Perm (Fin 5)) (i : Fin 5) : Finset (Fin 5) := (step a b)^[4] {i}

def numOrbits (a b : Perm (Fin 5)) : ℕ := (Finset.univ.image (reach a b)).card

def factCount (π : Perm (Fin 5)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * π) = k)).card

def rep : Fin 7 → Perm (Fin 5)
  | 0 => 1
  | 1 => swap 0 1
  | 2 => swap 0 1 * swap 2 3
  | 3 => swap 0 1 * swap 1 2
  | 4 => swap 0 1 * swap 1 2 * swap 3 4
  | 5 => swap 0 1 * swap 1 2 * swap 2 3
  | 6 => swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

def table : Fin 7 → Fin 5 → ℕ
  | 0 => ![24, 50, 35, 10, 1]
  | 1 => ![48, 52, 18, 2, 0]
  | 2 => ![80, 36, 4, 0, 0]
  | 3 => ![72, 42, 6, 0, 0]
  | 4 => ![108, 12, 0, 0, 0]
  | 5 => ![96, 24, 0, 0, 0]
  | 6 => ![120, 0, 0, 0, 0]
end Sublemma.Defs.mo_295285


