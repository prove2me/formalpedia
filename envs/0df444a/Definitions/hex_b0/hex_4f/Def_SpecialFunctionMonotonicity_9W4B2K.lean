-- Prove2me | Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
-- name    : SpecialFunctionMonotonicity_9W4B2K
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T21:55:16.912174+00:00
-- url     : https://prove2.me/theorems/b04f1283-e2de-5680-93db-8a284fab5301
-- title:
--   Core Lean 4 Definitions for Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polyg
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling Variance-Deficit and Pade Envelopes, O(n^-3) Wallis-Elliptic Sandwiches, and O(x^-6) Digamma-Harmonic Bounds** (`ARR-2026-0QZX22PPFQ9W4B2K`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SpecialFunctionMonotonicity.lean` ([AIRR.SCIENCE record `ARR-2026-0QZX22PPFQ9W4B2K`](https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean (definitions)

/-!
# Exact Special-Function Inequalities & Complete Monotonicity (Standalone Zero-Mathlib Lean 4.36.0)

Machine-checked formal certificates for all five main theorems of:
  "Exact Special-Function Inequalities and Complete Monotonicity:
   Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws,
   Binet-Stirling Variance-Deficit and Pade Envelopes, O(n^-3) Wallis-Elliptic Sandwiches,
   and O(x^-6) Digamma-Harmonic Bounds"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace SpecialFunctionMonotonicity

/-- Standard factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-! ### Section 2: Gautschi-Kershaw-Wendel Hyperbolic & AM-GM Complete Monotonicity Thresholds -/

/-! ### Section 3: All-Step (m, k) Polygamma Turan-Hankel Complete Monotonicity & Single-Crossing Laws -/

/-- Weighted sum helpers for the discrete single-crossing principle and Hankel Cauchy-Schwarz. -/
def sumF : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 + sumF ps

def sumFW : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.2 + sumFW ps

/-- Weighted Stieltjes moment sums for 2x2 Hankel determinant positivity. -/
def sumWAA : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * t.2.1 ^ 2 + sumWAA ts

def sumWBB : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * t.2.2 ^ 2 + sumWBB ts

def sumWAB : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * (t.2.1 * t.2.2) + sumWAB ts

/-! ### Section 4: Binet-Stirling Variance-Deficit Law, All-x>0 Pade Envelopes & Bernoulli Alternation -/

/-- Exact rational sum helpers (numerator, denominator) for Jensen's reciprocal variance-deficit identity.
    Each item is (p_i, u_i) with p_i >= 0, u_i >= 0, denominator d_i = D + u_i > 0 (representing 1 + u_i/D). -/
def addFrac (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def recipSum (D : Int) : List (Int × Int) → Int × Int
  | [] => (0, 1)
  | x :: xs => addFrac (x.1 * D, D + x.2) (recipSum D xs)

def varDeficitSum (D uBar : Int) : List (Int × Int) → Int × Int
  | [] => (0, 1)
  | x :: xs =>
    addFrac (x.1 * D * (x.2 - uBar) ^ 2, (D + uBar) ^ 2 * (D + x.2)) (varDeficitSum D uBar xs)

def sumP : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1 + sumP xs

def sumPU : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1 * x.2 + sumPU xs

/-- Geometric partial sum helper for the all-order Bernoulli partial-fraction kernel. -/
def altGeomPoly (t2 A : Int) : Nat → Int
  | 0 => 0
  | M + 1 => altGeomPoly t2 A M * A + ((-1) ^ M) * t2 ^ M

/-! ### Section 5: O(n^-3) Wallis-Ratio Rational & Square-Root Sandwiches & Complete Elliptic K(k) -/

/-- Exact integer Wallis double-factorial numerator (2n-1)!! and denominator (2n)!!. -/
def oddDF : Nat → Nat
  | 0 => 1
  | n + 1 => oddDF n * (2 * n + 1)

def evenDF : Nat → Nat
  | 0 => 1
  | n + 1 => evenDF n * (2 * n + 2)

/-! ### Section 6: O(x^-6) Digamma-Harmonic Complete Monotonicity & Pade Envelopes -/

/-- Telescoping sum helper for any integer sequence f : Nat -> Int. -/
def telescopeStepSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => telescopeStepSum f n + (f n - f (n + 1))

end SpecialFunctionMonotonicity


