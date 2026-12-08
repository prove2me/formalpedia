-- Prove2me | Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V
-- name    : BootstrapPercolationCore_9GTR9V
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T07:40:23.427916+00:00
-- url     : https://prove2.me/theorems/9a5b3eb5-1ceb-5ac8-845d-12b550c1259b
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstr
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstrap Percolation** (`ARR-2026-6J82K19XZT9GTR9V`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/BootstrapPercolationCore.lean` ([AIRR.SCIENCE record `ARR-2026-6J82K19XZT9GTR9V`](https://airr.science/papers/ARR-2026-6J82K19XZT9GTR9V/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstrap Percolation", AIRR.SCIENCE record ARR-2026-6J82K19XZT9GTR9V, https://airr.science/papers/ARR-2026-6J82K19XZT9GTR9V/ (DOI: 10.5281/zenodo.24651593) â€” lean/BootstrapPercolationCore.lean (definitions)

/-
  ARR-2026-6J82K19XZT9GTR9V v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Bootstrap Percolation Step & Iterate Monotonicity, r-Closed Barrier
  Fixed-Point Invariance (No External Infection at Any Time t), Half-Space Barrier
  Closure for r >= 2 on Z^d, and Exact Exponential Tower Strict Monotonicity.
-/

namespace BootstrapPercolationCore

/-! ## Section 1: Universal Abstract Bootstrap Percolation Operator on Finite Graphs -/

def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-- Number of neighbours of v in set A on finite graph Adj : Fin n -> Fin n -> Bool. -/
def nbrCount {n : Nat} (Adj : Fin n → Fin n → Bool) (A : Fin n → Bool) (v : Fin n) : Nat :=
  sumFin (fun u => if Adj v u && A u then 1 else 0)

/-- One step of r-neighbour bootstrap percolation: v is infected in step(A) iff v in A
    or nbrCount Adj A v >= r. -/
def bpStep {n : Nat} (Adj : Fin n → Fin n → Bool) (r : Nat) (A : Fin n → Bool) (v : Fin n) : Bool :=
  A v || decide (r ≤ nbrCount Adj A v)

/-- t-step iterate of r-neighbour bootstrap percolation. -/
def bpIter {n : Nat} (Adj : Fin n → Fin n → Bool) (r : Nat) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, A => A
  | t + 1, A => bpStep Adj r (bpIter Adj r t A)

/-- Set inclusion A <= B on Fin n -> Bool. -/
def SubSet {n : Nat} (A B : Fin n → Bool) : Prop :=
  ∀ v : Fin n, A v = true → B v = true

/-! ## Section 2: Universal r-Closed Barrier Invariance (No External Infection Ever!) -/

/-- A subset S is r-closed iff every vertex outside S has strictly fewer than r neighbours in S. -/
def IsRClosed {n : Nat} (Adj : Fin n → Fin n → Bool) (r : Nat) (S : Fin n → Bool) : Prop :=
  ∀ v : Fin n, S v = false → nbrCount Adj S v < r

/-! ## Section 3: Universal Half-Space Barrier Closure on Z^d for r >= 2 -/

/-! ## Section 4: Universal Exponential Tower Strict Monotonicity -/

/-- Base-2 exponential tower T(0) = 1, T(k+1) = 2^(T(k)). -/
def tower2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 ^ tower2 k

end BootstrapPercolationCore


