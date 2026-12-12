-- Prove2me | Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
-- name    : QuadraturePeanoGrussEuler_9Z99G8
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T17:15:03.202361+00:00
-- url     : https://prove2.me/theorems/68b15a39-9780-5ca2-9def-61c458b72cfa
-- title:
--   Core Lean 4 Definitions for Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Sim
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuadraturePeanoGrussEuler.lean` ([AIRR.SCIENCE record `ARR-2026-24GF4JK3S59Z99G8`](https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean (definitions)

/-!
# Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry
Standalone Zero-Mathlib Lean 4.36.0 Formalization (26 Substantive Theorems).

Machine-checked formal certificates for all five main theorems of:
  "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry:
   Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and
   Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign
   Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace QuadraturePeanoGrussEuler

-- ============================================================================
-- Core arithmetic helpers (every private helper is actively used below)
-- ============================================================================

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- Double sum `∑_{1 ≤ i < j ≤ n} g i j` on `Int`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

-- ============================================================================
-- SECTION 2: Generalized Ostrowski-Bullen-Simpson One-Parameter Peano Family &
-- Iyengar Exact Lipschitz Deficit (Theorems 1-6)
-- ============================================================================

/-- Cleared numerator of `960 * q^2 * L^2(K_{2, p/q})^2 = 20*p^2 - 15*p*q + 3*q^2`. -/
def k2L2Num (p q : Int) : Int :=
  20 * p ^ 2 - 15 * p * q + 3 * q ^ 2

/-- Cleared numerator of `24 * q^3 * L^1(K_{2, p/q}) = 8*p^3 - 3*p*q^2 + q^3` for `0 ≤ p/q ≤ 1/2`. -/
def k2L1LowNum (p q : Int) : Int :=
  8 * p ^ 3 - 3 * p * q ^ 2 + q ^ 3

/-- Cleared numerator of `24 * q * L^1(K_{2, p/q}) = 3*p - q` for `1/2 ≤ p/q ≤ 1`. -/
def k2L1HighNum (p q : Int) : Int :=
  3 * p - q

-- ============================================================================
-- SECTION 3: Higher-Order Newton-Cotes & Hermite-Corrected Simpson Peano Kernel
-- Sign-Definiteness Hierarchy (Theorems 7-12)
-- ============================================================================

/-- Exact check of Hermite-Corrected Simpson `Q_CS(x^d)` vs `1/(d+1)` cleared by `60 * 2^d * (d+1)`. -/
def checkHermiteSimpsonDeg (d : Nat) : Bool :=
  -- Q_CS(x^d) = (7*0^d + 16*(1/2)^d + 7*1)/30 + (d*0^{d-1} - d*1)/60
  -- Multiply by 60 * 2^d:
  -- = 2*(7*(if d=0 then 2^d else 0) + 16 + 7*2^d) + (if d=1 then 2^d else 0) - d*2^d
  let p2 : Int := (2 : Int) ^ d
  let f0 : Int := if d = 0 then 1 else 0
  let df0 : Int := if d = 1 then 1 else 0
  let lhs : Int := (2 * (7 * f0 * p2 + 16 + 7 * p2) + (df0 - (d : Int)) * p2) * ((d : Int) + 1)
  let rhs : Int := 60 * p2
  lhs == rhs

-- ============================================================================
-- SECTION 4: Quantitative Discrete Finite-N Gruss-Cebysev-Bhatia-Davis-Popoviciu
-- Deficit Identities & Sharp Even/Odd Law (Theorems 13-18)
-- ============================================================================

/-- Scaled discrete variance `N * ∑_{i=1}^N x_i^2 - (∑_{i=1}^N x_i)^2` on `Int`. -/
def scaledVar (x : Nat → Int) (N : Nat) : Int :=
  (N : Int) * sum1 (fun i => x i ^ 2) N - (sum1 x N) ^ 2

/-- Update coordinate `idx` of sequence `x` to value `val`. -/
def setAt (x : Nat → Int) (idx : Nat) (val : Int) (k : Nat) : Int :=
  if k = idx then val else x k

/-- Count of indices `k ∈ {1, ..., n}` with `x k = v`. -/
def countVal (x : Nat → Int) (v : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => countVal x v n + if x (n + 1) = v then 1 else 0

-- ============================================================================
-- SECTION 5: Opposite-Sign Euler-Maclaurin Bernoulli-Kernel Brackets
-- (Theorems 19-22)
-- ============================================================================

/-- Exact even Bernoulli numbers `B_{2k}` as `(numerator, denominator)` for `k = 1..5`. -/
def bernEven (k : Nat) : Int × Int :=
  match k with
  | 1 => (1, 6)
  | 2 => (-1, 30)
  | 3 => (1, 42)
  | 4 => (-1, 30)
  | 5 => (5, 66)
  | _ => (0, 1)

/-- Exact midpoint Bernoulli values `B_{2k}(1/2)` as `(numerator, denominator)` for `k = 1..5`. -/
def bernMid (k : Nat) : Int × Int :=
  match k with
  | 1 => (-1, 12)
  | 2 => (7, 240)
  | 3 => (-31, 1344)
  | 4 => (127, 3840)
  | 5 => (-2555, 33792)
  | _ => (0, 1)

/-- Check cleared multiplication-theorem identity `2^(2k-1) * B_{2k}(1/2) = -(2^(2k-1) - 1) * B_{2k}`
    with explicit nonzero denominator guards. -/
def checkBernMidRatio (k : Nat) : Bool :=
  let b0 := bernEven k
  let bh := bernMid k
  let p2 : Int := (2 : Int) ^ (2 * k - 1)
  (b0.2 > 0) && (bh.2 > 0) && (p2 * bh.1 * b0.2 == -(p2 - 1) * b0.1 * bh.2)

-- ============================================================================
-- SECTION 6: Weighted Hermite-Hadamard-Fejer-Bullen & 4-Point Refinement Chains
-- (Theorems 23-26)
-- ============================================================================

/-- Discrete composite trapezoid integral `f(0) + 2*(f(1) + ... + f(2n - 1)) + f(2n)`. -/
def discTrap (f : Nat → Int) (n : Nat) : Int :=
  f 0 + 2 * sum1 f (2 * n) - f (2 * n)

end QuadraturePeanoGrussEuler


