-- Prove2me | Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA
-- name    : IntRootFindingCore_9PVRQA
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T11:51:53.632886+00:00
-- url     : https://prove2.me/theorems/96adcb93-af6d-52af-a019-05c02ae50d7d
-- title:
--   Core Lean 4 Definitions for Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding** (`ARR-2026-06KPNWVHZG9PVRQA`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/IntRootFindingCore.lean` ([AIRR.SCIENCE record `ARR-2026-06KPNWVHZG9PVRQA`](https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean (definitions)

/-
  ARR-2026-06KPNWVHZG9PVRQA v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Integer Polynomial Factor Theorem ((x - y) | (P(x) - P(y))),
  Integer Root Divisibility of Constant Term, Graeffe Root-Squaring Identity,
  and Cauchy/Pellet Dominant-Term Root Exclusion Bound.
-/

namespace IntRootFindingCore

/-! ## Section 1: Integer Polynomial Evaluation (Horner Form) & Factor Divisibility -/

/-- Integer polynomial represented as coefficient list [a_0, a_1, ..., a_d] in Horner form:
    evalPoly [] x = 0; evalPoly (a :: p) x = a + x * evalPoly p x. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | a :: p, x => a + x * evalPoly p x

/-! ## Section 2: Universal Graeffe Root-Squaring Identity -/

/-- Even-indexed sub-polynomial P_even(t) and odd-indexed sub-polynomial P_odd(t). -/
def polyEven : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: polyEven rest

def polyOdd : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: polyOdd rest

/-! ## Section 3: Universal Pellet / Dominant-Term Root Exclusion Bound -/

/-- Exact integer absolute value. -/
def iabs (z : Int) : Int := if 0 ≤ z then z else -z

end IntRootFindingCore


