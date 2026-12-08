-- Prove2me | Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG
-- name    : DelegatedMenuCore_8D6VHG
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T07:59:23.304835+00:00
-- url     : https://prove2.me/theorems/21238908-4f21-5e0b-be8f-0de95b21fcc6
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Menu-Score, Knapsack Impossibility, and Bernstein Threshold-Guarantee Certificates for Do
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Menu-Score, Knapsack Impossibility, and Bernstein Threshold-Guarantee Certificates for Downward-Closed Delegated Choice** (`ARR-2026-5QHZQBZEGB8D6VHG`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/DelegatedMenuCore.lean` ([AIRR.SCIENCE record `ARR-2026-5QHZQBZEGB8D6VHG`](https://airr.science/papers/ARR-2026-5QHZQBZEGB8D6VHG/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Menu-Score, Knapsack Impossibility, and Bernstein Threshold-Guarantee Certificates for Downward-Closed Delegated Choice", AIRR.SCIENCE record ARR-2026-5QHZQBZEGB8D6VHG, https://airr.science/papers/ARR-2026-5QHZQBZEGB8D6VHG/ (DOI: 10.5281/zenodo.24648083) â€” lean/DelegatedMenuCore.lean (definitions)

/-
  ARR-2026-5QHZQBZEGB8D6VHG v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Lemma 2.1 Best-Response Inclusion-Maximality over Arbitrary Fin n,
  Capped-Menu Monotonicity, Exact 5-Item Knapsack Sub-1/2 Separation,
  and Arbitrary-Degree Bernstein Convex Lower Bound.
-/

namespace DelegatedMenuCore

/-! ## Section 1: Universal Best-Response Inclusion-Maximality (Lemma 2.1) -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def setUtil {n : Nat} (u : Fin n → Int) (S : Fin n → Bool) : Int :=
  sumFin (fun i => if S i then u i else 0)

/-! ## Section 2: Capped-Menu Monotonicity & Exact Knapsack Separation -/

def imin (a b : Int) : Int := if a ≤ b then a else b

/-! ## Section 3: Universal Arbitrary-Degree Bernstein Convex Lower Bound -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

def sumTo : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | d + 1, f => sumTo d f + f (d + 1)

def bernTerm (d k : Nat) (x y : Int) : Int :=
  (binom d k : Int) * (ipow x k * ipow y (d - k))

end DelegatedMenuCore


