-- Prove2me | Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2
-- name    : BesselTuranWronskianV3_8YDVC2
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T23:10:44.834616+00:00
-- url     : https://prove2.me/theorems/3564161a-9052-52c5-9024-399dfc4f694f
-- title:
--   Core Lean 4 Definitions for Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local Resolution of the Alternating-Parity Positivity Problem** (`ARR-2026-72G1SSCNNG8YDVC2`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BesselTuranWronskianV3.lean` ([AIRR.SCIENCE record `ARR-2026-72G1SSCNNG8YDVC2`](https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean (definitions)

/-
  BesselTuranWronskianV3.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for AIRR record
  ARR-2026-72G1SSCNNG8YDVC2 (v3):
  "Weighted Turan Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization,
   Positive Bessel Integral Identities, and Global/Local Resolution of the
   Alternating-Parity Positivity Problem"

  Zero external dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

namespace BesselTuranWronskianV3

-- ============================================================================
-- Section 1: Theorem 1 — Weighted Turan Exact Factorization, Amos Calibration,
--            Weight-Uniqueness Rigidity, and Determinant Chain Ordering
-- ============================================================================

-- ============================================================================
-- Section 2: Theorem 2 — Exact Wronskian Antisymmetrization &
--            Positive Tent-Chebyshev sin^3(t) Identity (Arbitrary m < n)
-- ============================================================================

/-- Sum of f(1) + f(2) + ... + f(N). -/
def sum1N : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | N + 1, f => sum1N N f + f (N + 1)

/-- Strict upper-triangular sum sum_{1 <= m < n <= N} g(m, n). -/
def sumPairs : Nat -> (Nat -> Nat -> Int) -> Int
  | 0, _ => 0
  | N + 1, g => sumPairs N g + sum1N N (fun m => g m (N + 1))

/-- Positive tent-Chebyshev coefficient c_k(m, n) for 1 <= m < n (p = n - m, q = n + m),
    indexed by step j = 0, 1, ..., (q - 2 - k0)/2 where k = k0 + 2*j (k0 = 1 if p odd, 2 if p even).
    Exact formula: c_k = min(m * k, p * (q - k) / 2). -/
def tentCoeff (m n k : Nat) : Int :=
  let p : Int := (n : Int) - (m : Int)
  let q : Int := (n : Int) + (m : Int)
  if (k : Int) ≤ p then (m : Int) * (k : Int)
  else (p * (q - (k : Int))) / 2

/-- Sum over step index j = 0..count-1 at frequency k = k0 + 2*j. -/
def sumStep2 : Nat -> Nat -> (Nat -> Int) -> Int
  | _, 0, _ => 0
  | k0, count + 1, f => sumStep2 k0 count f + f (k0 + 2 * count)

/-- Helper: discrete second-difference operator on odd-extended sequence s : Nat -> Int
    (representing s(k) = sin(k t), with s(0) = 0 and s(-1) = -s(1)):
      diff2 s k = 2*s(k) - s(k + 2) - (if k == 1 then -s(1) else s(k - 2)).
    Note that for s(k) = sin(k t), diff2 s k = 4 * sin^2(t) * sin(k t) for ALL k >= 1! -/
def diff2 (s : Nat -> Int) (k : Nat) : Int :=
  2 * s k - s (k + 2) - (if k == 1 then -s 1 else s (k - 2))

-- ============================================================================
-- Section 3: Theorem 3 — Exact F_A Regrouping, Triple-Zero Telescoping at pi,
--            and Pointwise Positive Integral Kernel Cancellation
-- ============================================================================

/-- Coefficient A_k(R) = (k - 1)*R(k - 2)*R(k - 1) + (k + 1)*R(k - 1)*R(k) for k >= 1
    (with R(j) representing r_j^2 = (I_{j+1}(beta)/I_1(beta))^2; k=1 boundary term vanishes!). -/
def coeffA (R : Nat -> Int) (k : Nat) : Int :=
  if k == 0 then 0
  else if k == 1 then 2 * R 0 * R 1
  else ((k - 1 : Nat) : Int) * R (k - 2) * R (k - 1) + ((k + 1 : Nat) : Int) * R (k - 1) * R k

/-- Alternating sign (-1)^k in Int. -/
def altSign (k : Nat) : Int := if k % 2 == 0 then 1 else -1

-- ============================================================================
-- Section 4: Term-by-Term Bessel Power-Series Ratio Bounds & c_{1,2} Lower Bound
-- ============================================================================

/-- Standard Nat factorial. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

-- ============================================================================
-- Section 5: Zero-Axiom Concrete Kernel Certificates (decide, 0 axioms)
-- ============================================================================

end BesselTuranWronskianV3


