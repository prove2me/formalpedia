-- Prove2me | Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q
-- name    : DownwardClosedDelegationCore_84PR9Q
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T04:55:34.782625+00:00
-- url     : https://prove2.me/theorems/8f831632-5184-5205-88ab-0260b228e269
-- title:
--   Core Lean 4 Definitions for Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/DownwardClosedDelegationCore.lean` ([AIRR.SCIENCE record `ARR-2026-33WRPE9H2N84PR9Q`](https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean (definitions)

/-
  ARR-2026-33WRPE9H2N84PR9Q v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Arbitrary-Degree Binomial-Bernstein Partition of Unity and Positivity Cone,
  Universal Popoviciu / Clipped-Variance Upper Bound over Fin n,
  Downward-Closed Set-System Stability, and Exact Integer-Scaled Delegation Threshold Bounds.
-/

namespace DownwardClosedDelegationCore

/-! ## Section 1: Universal Arbitrary-Degree Binomial-Bernstein Partition of Unity & Positivity Cone -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

/-- Exact sum over k = 0 .. d inclusive. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | d + 1, f => sumTo d f + f (d + 1)

/-- Homogeneous degree-d Bernstein basis term C(d, k) * x^k * y^(d - k). -/
def bernsteinTerm (d k : Nat) (x y : Int) : Int :=
  (binom d k : Int) * (ipow x k * ipow y (d - k))

/-! ## Section 2: Universal Popoviciu / Bounded-Variance Upper Bound over Fin n -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-! ## Section 3: Universal Downward-Closed Stability & Exact Delegation Separation Bounds -/

end DownwardClosedDelegationCore


