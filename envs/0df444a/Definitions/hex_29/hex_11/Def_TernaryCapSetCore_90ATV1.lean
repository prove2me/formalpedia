-- Prove2me | Definitions.hex_29.hex_11.Def_TernaryCapSetCore_90ATV1
-- name    : TernaryCapSetCore_90ATV1
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T05:02:20.135105+00:00
-- url     : https://prove2.me/theorems/2911ea01-f66a-53d3-8118-e5e80212fd5c
-- title:
--   Core Lean 4 Definitions for Constructive Algebraic, Synchronization, and Pure-Integer Perron Certificates for the Lambda > 2.229206 Ternary Cap-Set
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Algebraic, Synchronization, and Pure-Integer Perron Certificates for the Lambda > 2.229206 Ternary Cap-Set Growth Lower Bound** (`ARR-2026-7WG098440Z90ATV1`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/TernaryCapSetCore.lean` ([AIRR.SCIENCE record `ARR-2026-7WG098440Z90ATV1`](https://airr.science/papers/ARR-2026-7WG098440Z90ATV1/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Algebraic, Synchronization, and Pure-Integer Perron Certificates for the Lambda > 2.229206 Ternary Cap-Set Growth Lower Bound", AIRR.SCIENCE record ARR-2026-7WG098440Z90ATV1, https://airr.science/papers/ARR-2026-7WG098440Z90ATV1/ (DOI: 10.5281/zenodo.24645637) â€” lean/TernaryCapSetCore.lean (definitions)

/-
  ARR-2026-7WG098440Z90ATV1 v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal F_3^d Collinear Completion & Affine Invariance of Ternary Cap Sets,
  Arbitrary-n Perron Nonnegative Matrix Cone Iteration,
  and Exact Power Monotonicity for Integer Growth Brackets.
-/

namespace TernaryCapSetCore

/-! ## Section 1: Universal F_3^d Collinear Completion & Affine Invariance -/

/-! ## Section 2: Arbitrary-n Perron Nonnegative Cone Iteration & Power Monotonicity -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def matVec {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) : Fin n → Int :=
  fun i => sumFin (fun j => M i j * v j)

def matPowVec {n : Nat} (M : Fin n → Fin n → Int) : Nat → (Fin n → Int) → (Fin n → Int)
  | 0, v => v
  | k + 1, v => matVec M (matPowVec M k v)

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * ipow x k

end TernaryCapSetCore


