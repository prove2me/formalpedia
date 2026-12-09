-- Prove2me | Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN
-- name    : TwistedTorusOddEvenCore_8DVBVN
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T17:12:04.315179+00:00
-- url     : https://prove2.me/theorems/cbe8ce6a-2b45-5853-b7c9-0c6c717dc814
-- title:
--   Core Lean 4 Definitions for Exact Chebyshev-Pell Pseudodeterminant, Universal Column-Sum Smith Normal Form Reduction, and Gauss-Lemma Positive Inert
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Chebyshev-Pell Pseudodeterminant, Universal Column-Sum Smith Normal Form Reduction, and Gauss-Lemma Positive Inertia of Odd-Stride Even-Ring Twisted Tori T(2p+1, 2r)** (`ARR-2026-6WA0H7QXH28DVBVN`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TwistedTorusOddEvenCore.lean` ([AIRR.SCIENCE record `ARR-2026-6WA0H7QXH28DVBVN`](https://airr.science/papers/ARR-2026-6WA0H7QXH28DVBVN/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Chebyshev-Pell Pseudodeterminant, Universal Column-Sum Smith Normal Form Reduction, and Gauss-Lemma Positive Inertia of Odd-Stride Even-Ring Twisted Tori ", AIRR.SCIENCE record ARR-2026-6WA0H7QXH28DVBVN, https://airr.science/papers/ARR-2026-6WA0H7QXH28DVBVN/ â€” src/lean/TwistedTorusOddEvenCore.lean (definitions)

/-
  TwistedTorusOddEvenCore.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for Frontier F91 (ARR-2026-6WA0H7QXH28DVBVN):
  Odd-Stride Even-Ring Twisted Tori T(2p + 1, 2r).

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace TwistedTorusOddEven

/-- Perron eigenvalue of D(T(2p + 1, 2r)). -/
def lam0 (p r : Int) : Int :=
  r * (2 * p * p + 2 * p * r + 2 * p + r) - p

/-- Natural-number Perron eigenvalue of D(T(2p + 1, 2r)). -/
def lam0Nat (p r : Nat) : Nat :=
  r * (2 * p * p + 2 * p * r + 2 * p + r) - p

/-- Unified Chebyshev-Pell linear recurrence X_{s+2} = (6p + 4) X_{s+1} - p^2 X_s. -/
def chebSeq (p x1 : Int) : Nat -> Int
  | 0 => 1
  | 1 => x1
  | s + 2 => (6 * p + 4) * chebSeq p x1 (s + 1) - p * p * chebSeq p x1 s

/-- Even-r Chebyshev-Pell sequence A_s(p): A_0 = 1, A_1 = 3p + 2. -/
def chebA (p : Int) (s : Nat) : Int := chebSeq p (3 * p + 2) s

/-- Odd-r Chebyshev-Pell sequence B_s(p): B_0 = 1, B_1 = 7p + 4. -/
def chebB (p : Int) (s : Nat) : Int := chebSeq p (7 * p + 4) s

/-- Gauss's Lemma half-interval count mu(a, q) for odd q = 2p + 1. -/
def gaussMu (a q : Nat) : Nat :=
  let p := (q - 1) / 2
  (List.range p).foldl (fun acc i =>
    let u := i + 1
    if (u * a) % q > p then acc + 1 else acc) 0

end TwistedTorusOddEven


