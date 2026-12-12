-- Prove2me | Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
-- name    : IntervalOrderBalanceCore_9TT8J0
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T02:16:19.569137+00:00
-- url     : https://prove2.me/theorems/99a6a271-bd97-5f89-82d1-adc3af7cb4f3
-- title:
--   Core Lean 4 Definitions for Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders** (`ARR-2026-1B1SVPK1E49TT8J0`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/IntervalOrderBalanceCore.lean` ([AIRR.SCIENCE record `ARR-2026-1B1SVPK1E49TT8J0`](https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean (definitions)

/-
  IntervalOrderBalanceCore.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for Frontier F18:
  "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional
   1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders"

  Strictly constructive (propext and Quot.sound only; 0 sorry, 0 grind, 0 custom axioms).
-/

namespace IntervalOrderBalance

/-! ## 1. Interval-Order Pair Dichotomy and Adjacent-Swap Validity -/

/-- Interval order relation: [l1, r1] < [l2, r2] iff r1 < l2. -/
def ivLt (a b : Int × Int) : Prop := a.2 < b.1

/-- Type I (Dominance) overlap: a starts <= b and ends <= b (D(a) subset D(b), U(b) subset U(a)). -/
def ivDom (a b : Int × Int) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- Type II (Nested) overlap: a contains b (D(a) subset D(b) and U(a) subset U(b)). -/
def ivNest (a b : Int × Int) : Prop := a.1 ≤ b.1 ∧ b.2 ≤ a.2

/-! ## 2. Universal Log-Concave Second-Moment Inequality over Arbitrary Finite Prefixes -/

/-- Partial sum P_N(f) = sum_{i=0}^{N-1} f(i). -/
def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => partialSum f n + f n

/-- Partial first moment S_N(f) = sum_{i=0}^{N-1} (i+1) * f(i). -/
def partialMoment (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => partialMoment f n + (n + 1) * f n

/-- Prefix of the n-th diagonal sum: sum_{i=0}^{k-1} f(i) * f(n - i). -/
def rowDiagPrefix (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rowDiagPrefix f n k + f k * f (n - k)

/-- Sum of the first N full diagonals: sum_{m=0}^{N-1} sum_{i=0}^{m} f(i)*f(m-i). -/
def sumDiags (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumDiags f n + rowDiagPrefix f n (n + 1)

/-- Row-wise sum of the lower-left triangle {(i,j) : i < k, i + j < N}. -/
def triSum (f : Nat → Nat) (N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => triSum f N k + f k * partialSum f (N - k)

/-! ## 3. Exact Left-Packing Linear Tangent & Zero-Loss Quadratic Bound -/

/-- Triangular sum helper: sum_{j=0}^{k-1} 2*(m - 1 - j)*a0 for k <= m. -/
def triSlack (m a0 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => triSlack m a0 k + 2 * (m - 1 - k) * a0

/-! ## 4. Exact Sharp Nested-Pair Balance Laws (1/3 at delta<=2/3 and 2/7 at delta<=1) -/

/-! ## 5. Exact k-Separator and Single-Separator Bijection Balance Theorems -/

/-! ## 6. Sparse-Middle Height-3 Helly Pigeonhole Reduction -/

/-- Count of indices in {0, ..., L-1} where predicate P is false. -/
def countFalse (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countFalse P n + if P n then 0 else 1

/-! ## 7. Linear-Sum and Twin-Reduction Laws -/

end IntervalOrderBalance

-- Exhaustive axiom hygiene audit across ALL 28 public theorems (strictly constructive: subsets of {propext, Quot.sound} only):


