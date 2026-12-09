-- Prove2me | Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6
-- name    : CirculantCompanionSNFCore_8K59M6
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T23:34:45.984139+00:00
-- url     : https://prove2.me/theorems/15ef0205-6f11-57c3-aca1-6c6ce5b10ff6
-- title:
--   Core Lean 4 Definitions for Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification of Twisted Square Cycles, and Exact 2-Adic Lifting of Signless Laplacians Q(C_n^2)** (`ARR-2026-1V76912RSB8K59M6`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CirculantCompanionSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-1V76912RSB8K59M6`](https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean (definitions)

/-!
  Frontier F108 (ARR-2026-1V76912RSB8K59M6):
  Standalone, Mathlib-free, strictly constructive Lean 4.36.0 arithmetic core
  certifying scalar Nat dimension balances, Lucas/Fibonacci recurrences and
  mod-5 non-divisibility (5 nmid L_n), 2-adic exponent chains for Q(C_n^2),
  and divisibility invariants for Companion-Matrix Ring Duality.

  Scope disclosure: This file formalizes scalar natural-number arithmetic,
  recurrence, congruence, and divisibility invariants only; matrix ring
  isomorphisms, Hensel factorizations, and SNF theorems are proved analytically
  in the manuscript and verified in exact Python.
-/

namespace CirculantCompanionCore

/-- Fibonacci sequence F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Lucas sequence L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n. -/
def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

end CirculantCompanionCore


