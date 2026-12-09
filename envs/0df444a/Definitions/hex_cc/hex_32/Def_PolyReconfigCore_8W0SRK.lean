-- Prove2me | Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK
-- name    : PolyReconfigCore_8W0SRK
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T23:18:31.631295+00:00
-- url     : https://prove2.me/theorems/cc32b580-0140-55ef-93e9-f13e6d61be79
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Couplin
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates** (`ARR-2026-2FNF76TQBF8W0SRK`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/PolyReconfigCore.lean` ([AIRR.SCIENCE record `ARR-2026-2FNF76TQBF8W0SRK`](https://airr.science/papers/ARR-2026-2FNF76TQBF8W0SRK/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates", AIRR.SCIENCE record ARR-2026-2FNF76TQBF8W0SRK, https://airr.science/papers/ARR-2026-2FNF76TQBF8W0SRK/ (DOI: 10.5281/zenodo.24645616) â€” lean/PolyReconfigCore.lean (definitions)

/-
  ARR-2026-2FNF76TQBF8W0SRK v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Arbitrary-n Gram Sum-of-Squares Zero Uniqueness, 2D Discrete-Tomography
  Basic-Switch X-Ray Invariance, Geometric-Sum (1 - x^m) Telescoping,
  and Legendre k=2 r^2-Cancellation & Parity Laws.
-/

namespace PolyReconfigCore

/-! ## Section 1: Universal Arbitrary-n Gram Sum-of-Squares Zero Uniqueness -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-! ## Section 2: 2D Discrete Tomography Switch & Geometric-Sum (1 - x^m) Telescoping -/

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

def geomSum (x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geomSum x n + ipow x n

/-! ## Section 3: Theorem 1.6 k=2 r^2-Cancellation & Legendre Parity -/

end PolyReconfigCore


