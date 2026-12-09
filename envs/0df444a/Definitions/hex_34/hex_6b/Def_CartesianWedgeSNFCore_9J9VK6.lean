-- Prove2me | Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6
-- name    : CartesianWedgeSNFCore_9J9VK6
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T10:20:15.920285+00:00
-- url     : https://prove2.me/theorems/346b893a-f3e3-591d-acb4-5623c84b9acc
-- title:
--   Core Lean 4 Definitions for Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ... [] G_d** (`ARR-2026-0VV665Y7NH9J9VK6`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CartesianWedgeSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-0VV665Y7NH9J9VK6`](https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean (definitions)

/-
  CartesianWedgeSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for Frontier F92 (ARR-2026-0VV665Y7NH9J9VK6):
  Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form,
  and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products.

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace CartesianWedgeSNF

/-- Product of a list of natural numbers. -/
def listProd : List Nat -> Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Sum of (n_t - 1) over a list of orders. -/
def sumMinusOne : List Nat -> Nat
  | [] => 0
  | x :: xs => (x - 1) + sumMinusOne xs

/-- Product of n_t^{n_t} over a list of orders. -/
def selfPowProd : List Nat -> Nat
  | [] => 1
  | x :: xs => (x ^ x) * selfPowProd xs

/-- Division-free Gram determinant prod_t (N / n_t)^{n_t - 1} parameterized by total N. -/
def gramProdAux (N : Nat) : List Nat -> Nat
  | [] => 1
  | x :: xs => ((N / x) ^ (x - 1)) * gramProdAux N xs

end CartesianWedgeSNF


