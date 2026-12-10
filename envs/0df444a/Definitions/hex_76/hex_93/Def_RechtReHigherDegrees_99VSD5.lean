-- Prove2me | Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5
-- name    : RechtReHigherDegrees_99VSD5
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T03:25:22.888885+00:00
-- url     : https://prove2.me/theorems/7693d22e-8acc-5976-885a-93c078043fdb
-- title:
--   Core Lean 4 Definitions for Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Boun
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re Noncommutative AM-GM Conjecture** (`ARR-2026-361KBXV4HJ99VSD5`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/RechtReHigherDegrees.lean` ([AIRR.SCIENCE record `ARR-2026-361KBXV4HJ99VSD5`](https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean (definitions)

/-
  RechtReHigherDegrees.lean
  Constructive Init-only Lean 4.36.0 Formalization for Cycle 33 (ARR-2026-361KBXV4HJ99VSD5):
  Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law,
  Uniform All-m >= 5 Lower Refutation (1/2 csc^2(pi/(2m))), and First Explicit Upper-Bound
  Refutations (W_{m,n} not <= I for all m >= 20, beginning at (20,20)).

  Strict Axiom Hygiene:
  - Zero external imports (pure Lean 4.36.0 Init only).
  - Zero sorryAx, zero Classical.choice, zero Lean.ofReduceBool.
  - Compiled with -DwarningAsError=true (zero warnings).
-/

namespace RechtReHigherDegrees

/-! ## Section 1: Exact Integer 2x2 Transfer-Matrix Engine (Cleared Denominators) -/

/-- A 2x2 integer matrix representing cleared T_int(n, p, q) = D * T(n, p/q). -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq

/-- Exact multiplication of 2x2 integer matrices. -/
def Mat2.mul (X Y : Mat2) : Mat2 :=
  { a11 := X.a11 * Y.a11 + X.a12 * Y.a21
    a12 := X.a11 * Y.a12 + X.a12 * Y.a22
    a21 := X.a21 * Y.a11 + X.a22 * Y.a21
    a22 := X.a21 * Y.a12 + X.a22 * Y.a22 }

/-- Identity 2x2 integer matrix. -/
def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

/-- Exact matrix power X^m in Z^{2x2}. -/
def Mat2.pow (X : Mat2) : Nat → Mat2
  | 0 => Mat2.id
  | m + 1 => Mat2.mul (Mat2.pow X m) X

/-- Exact integer power d^m. -/
def intPow (d : Int) : Nat → Int
  | 0 => 1
  | m + 1 => intPow d m * d

/-- Common cleared denominator D(n, q) = q * (n - 1) * (n - 2). -/
def tDen (n q : Int) : Int := q * (n - 1) * (n - 2)

/-- Cleared 2x2 transfer matrix T_int(n, p, q) = D(n, q) * T(n, p/q):
    T(n, lam) = [[1, -(lam - 1)/(n - 1)], [1, (n + 2 - 2*lam)/(n - 2)]]. -/
def tMat (n p q : Int) : Mat2 :=
  let D := tDen n q
  { a11 := D
    a12 := -(p - q) * (n - 2)
    a21 := D
    a22 := ((n + 2) * q - 2 * p) * (n - 1) }

/-- Exact numerator of (T(n, p/q)^m)_{1,1} over D(n, q)^m. -/
def transferNum (m : Nat) (n p q : Int) : Int :=
  (Mat2.pow (tMat n p q) m).a11

/-- Exact denominator D(n, q)^m of (T(n, p/q)^m)_{1,1}. -/
def transferDen (m : Nat) (n q : Int) : Int :=
  intPow (tDen n q) m

/-- Predicate: parameters (n, p, q) define a valid rank-(n-1) PSD equivariant family
    (n >= 4, q > 0, q <= p <= n * q so 1 <= lam <= n and mu = (n - lam)/(n - 2) >= 0). -/
def validFamily (n p q : Int) : Prop :=
  n ≥ 4 ∧ q > 0 ∧ q ≤ p ∧ p ≤ n * q

/-! ## Section 2: Exact Kernel-Verified Lower Refutations for m = 5, 6, 7, 8 -/

/-! ## Section 3: First Constructive Upper-Bound Refutations (W_{m,n} not <= I for m >= 20) -/

/-! ## Section 4: Universal Symbolic Transfer-Matrix & Archimedes Threshold Laws -/

/-- Cleared determinant numerator (n-1)(n+2-2*lam) + (n-2)(lam-1) and denominator (n-1)(n-2). -/
def detTNum (n lam : Int) : Int := (n - 1) * (n + 2 - 2 * lam) + (n - 2) * (lam - 1)
def detTDen (n : Int) : Int := (n - 1) * (n - 2)

end RechtReHigherDegrees


