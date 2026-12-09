-- Prove2me | Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC
-- name    : TorusFiniteDiffCore_8YK9DC
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T02:33:14.362421+00:00
-- url     : https://prove2.me/theorems/0e5fe608-ba57-5be9-95bc-d089f73b8ae7
-- title:
--   Core Lean 4 Definitions for Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, C
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Torus Approximations** (`ARR-2026-35T3DP66VF8YK9DC`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/TorusFiniteDiffCore.lean` ([AIRR.SCIENCE record `ARR-2026-35T3DP66VF8YK9DC`](https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean (definitions)

/-
  ARR-2026-35T3DP66VF8YK9DC v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Forward-Difference Operator Linearity & Monomial Vanishing,
  Constructive Two-Modulus Chinese Remainder Theorem, and Symmetric Torus Rounding Bounds.
-/

namespace TorusFiniteDiffCore

/-! ## Section 1: Universal Forward-Difference Operator on Z -/

/-- Recursive k-th forward difference operator (Delta^k f)(x) on f : Int -> Int. -/
def fwdDiff : Nat → (Int → Int) → Int → Int
  | 0, f, x => f x
  | k + 1, f, x => fwdDiff k f (x + 1) - fwdDiff k f x

/-- Integer power x^d on Int. -/
def ipow : Int → Nat → Int
  | _, 0 => 1
  | x, d + 1 => x * ipow x d

/-- Exact integer prefix sum sum_{j=0}^{n-1} f(j). -/
def sumUpTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumUpTo n f + f n

/-! ## Section 2: Constructive Chinese Remainder Theorem (CRT) -/

/-! ## Section 3: Universal Symmetric Torus Rounding & Modular Distance Bound -/

/-- Centered representative of a modulo m (for m > 0): maps into (-m/2, m/2]. -/
def symMod (a m : Int) : Int :=
  let r := a % m
  if 2 * r > m then r - m else r

end TorusFiniteDiffCore


