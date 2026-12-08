-- Prove2me | Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ
-- name    : FreeProbCore_8B4TNQ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T21:55:58.497598+00:00
-- url     : https://prove2.me/theorems/8479be1d-5a7a-5d08-84e2-0d6bab1c1ff2
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Free-Probability Certificates for Sparse Random Hamiltonians, Non-Crossing Cumulant Bijec
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Free-Probability Certificates for Sparse Random Hamiltonians, Non-Crossing Cumulant Bijections, and Spiked Spectral Phase Transitions** (`ARR-2026-7B10MGCZ808B4TNQ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/FreeProbCore.lean` ([AIRR.SCIENCE record `ARR-2026-7B10MGCZ808B4TNQ`](https://airr.science/papers/ARR-2026-7B10MGCZ808B4TNQ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Free-Probability Certificates for Sparse Random Hamiltonians, Non-Crossing Cumulant Bijections, and Spiked Spectral Phase Transit", AIRR.SCIENCE record ARR-2026-7B10MGCZ808B4TNQ, https://airr.science/papers/ARR-2026-7B10MGCZ808B4TNQ/ (DOI: 10.5281/zenodo.24646473) â€” lean/FreeProbCore.lean (definitions)

/-
  ARR-2026-7B10MGCZ808B4TNQ v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Inductive Catalan Semicircle Positivity, Arbitrary-Qubit Binary Symplectic
  Pauli Commutation Algebra, Exact Order-4/6 Non-Crossing Moment-Cumulant Inversion,
  and Exponential Precision Separation (2^b)^2 < 2^n.
-/

namespace FreeProbCore

/-! ## Section 1: Universal Inductive Catalan Positivity & Semicircle Moments -/

def sumFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFinNat (fun i => f i.castSucc) + f (Fin.last _)

def catalanVec : (n : Nat) → (Fin (n + 1) → Nat)
  | 0 => fun _ => 1
  | n + 1 =>
      let prev := catalanVec n
      fun i =>
        if h : i.val < n + 1 then prev ⟨i.val, h⟩
        else sumFinNat (fun j : Fin (n + 1) => prev j * prev ⟨n - j.val, by omega⟩)

def catalan (n : Nat) : Nat := catalanVec n (Fin.last n)

/-! ## Section 2: Arbitrary-Qubit Binary Symplectic Pauli Commutation Algebra -/

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Binary symplectic inner product omega((x,z), (x',z')) mod 2 on n qubits. -/
def sympForm {n : Nat} (x z x' z' : Fin n → Bool) : Nat :=
  (sumFinNat (fun i => b2n (x i) * b2n (z' i) + b2n (z i) * b2n (x' i))) % 2

/-! ## Section 3: Exact Order-4/6 Non-Crossing Inversion & Precision Barrier -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

end FreeProbCore


