-- Prove2me | Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
-- name    : CartanKillingClosureChevalleyRicci_8J6A8S
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T05:00:43.024645+00:00
-- url     : https://prove2.me/theorems/bedf5142-76c7-56a3-918f-d4711f523e56
-- title:
--   Core Lean 4 Definitions for Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Constant Collapse, and Self-Dual W(F_4) RG-Bridge Optimality** (`ARR-2026-1YEPNQ1A288J6A8S`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/CartanKillingClosureChevalleyRicci.lean` ([AIRR.SCIENCE record `ARR-2026-1YEPNQ1A288J6A8S`](https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean (definitions)

/-
  Cycle 23 v1.0.1 Standalone Zero-Mathlib Lean 4.36.0 Verification Module
  Paper: ARR-2026-1YEPNQ1A288J6A8S v1
  "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy:
   Unconditional All-Rank Global Equality for B_n and C_n, Structure-Constant Collapse,
   and Self-Dual W(F_4) RG-Bridge Optimality"

  Zero Mathlib imports (`Init`-only), zero `sorry`, zero custom axioms, zero `native_decide`.
  Matrix-level formalization (`Mat2` and `Mat3`): all traces, determinants, Sylvester leading
  principal minors, exact quadratic discriminants, strict monotonicity/convexity root-uniqueness
  proofs, and ordering inequalities are derived directly from the explicit quotient matrix entries.
  Verified under `lean -DwarningAsError=true`.
-/

namespace CartanKillingClosureChevalleyRicci

-- ============================================================================
-- Matrix Structures (Mat2, Mat3) and Pure-Init Positivity Helpers
-- ============================================================================

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

def Mat2.tr (M : Mat2) : Int := M.a11 + M.a22
def Mat2.det (M : Mat2) : Int := M.a11 * M.a22 - M.a12 * M.a21

structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int

def Mat3.minor1 (M : Mat3) : Int := M.a11
def Mat3.minor2 (M : Mat3) : Int := M.a11 * M.a22 - M.a12 * M.a21
def Mat3.minor3 (M : Mat3) : Int :=
  M.a11 * (M.a22 * M.a33 - M.a23 * M.a32)
  - M.a12 * (M.a21 * M.a33 - M.a23 * M.a31)
  + M.a13 * (M.a21 * M.a32 - M.a22 * M.a31)

-- ============================================================================
-- SECTION 1: UNCONDITIONAL ALL-n CLOSURE OF SYMPLECTIC C_n (THEOREMS 1-4)
-- ============================================================================

/-- Integer-scaled symmetrized even-swap 3x3 matrix 12 * D_n * G * Q_+^(S)(C_n),
    where D_n = n(n-1)(n+1) and G = diag(1, 1, 2(n-2)). -/
def mat_Cn_Qp (n : Int) : Mat3 :=
  { a11 := 3 * (4 * n ^ 4 - n ^ 3 - 6 * n ^ 2 - n + 1)
    a12 := -3 * (2 * n ^ 2 + 2 * n - 1)
    a13 := -6 * (n - 2) * (2 * n ^ 2 + 2 * n - 1)
    a21 := -3 * (2 * n ^ 2 + 2 * n - 1)
    a22 := 22 * n ^ 4 - 29 * n ^ 3 - 28 * n ^ 2 + 23 * n + 3
    a23 := -2 * (n - 2) * (8 * n ^ 3 + 6 * n ^ 2 - 2 * n - 3)
    a31 := -6 * (n - 2) * (2 * n ^ 2 + 2 * n - 1)
    a32 := -2 * (n - 2) * (8 * n ^ 3 + 6 * n ^ 2 - 2 * n - 3)
    a33 := 4 * (n - 2) * (3 * n ^ 4 + n ^ 3 + 3 * n ^ 2 + 8 * n - 6) }

/-- Integer-scaled symmetrized odd-swap 3x3 matrix 12 * G * Q_-^(S)(C_n). -/
def mat_Cn_Qm (n : Int) : Mat3 :=
  { a11 := 3 * (4 * n - 5)
    a12 := -12
    a13 := -24 * (n - 2)
    a21 := -12
    a22 := 22 * n - 29
    a23 := -24 * (n - 2)
    a31 := -24 * (n - 2)
    a32 := -24 * (n - 2)
    a33 := 12 * (n - 2) * (n + 7) }

-- ============================================================================
-- SECTION 2: UNCONDITIONAL ALL-n CLOSURE OF ORTHOGONAL B_n (THEOREMS 5-10)
-- ============================================================================

/-- Shifted integer-scaled 2x2 matrix 4(2n-3) * (Q_odd(B_n) - ((n-2)/2)*I). -/
def mat_Bn_Qodd_shifted (n : Int) : Mat2 :=
  { a11 := (20 * n ^ 2 - 48 * n + 23) - 2 * (2 * n - 3) * (n - 2)
    a12 := -16 * (n - 2) * (n - 1)
    a21 := -8 * (n - 1)
    a22 := 2 * (2 * n ^ 2 + n - 4) - 2 * (2 * n - 3) * (n - 2) }

/-- Shifted integer-scaled 2x2 matrix 4n P_n * (Q_S^triv(B_n) - ((n-2)/2)*I). -/
def mat_Bn_QStriv_shifted (n : Int) : Mat2 :=
  let P := 2 * n ^ 2 - 2 * n - 1
  { a11 := (4 * n ^ 4 - 6 * n ^ 3 + 3 * n - 3) - 2 * n * P * (n - 2)
    a12 := -(4 * n ^ 3 - 4 * n ^ 2 - 4 * n + 3)
    a21 := -(4 * n ^ 3 - 4 * n ^ 2 - 4 * n + 3)
    a22 := (4 * n ^ 4 - 2 * n ^ 3 - 4 * n ^ 2 + n - 3) - 2 * n * P * (n - 2) }

-- ============================================================================
-- SECTION 3: WEIGHTED C_n MASTER LAW & CHEVALLEY SIGN DICHOTOMY (THEOREMS 11-20)
-- ============================================================================

/-- Integer-scaled 2x2 short-root trivial matrix 1360 * E_n * Q_S^triv(B_n^Chev). -/
def mat_Bn_Chev_QStriv (n : Int) : Mat2 :=
  { a11 := 32368 * n ^ 4 - 118779 * n ^ 3 + 135552 * n ^ 2 - 42522 * n - 7680
    a12 := 2 * (6936 * n ^ 4 - 25313 * n ^ 3 + 28784 * n ^ 2 - 9934 * n - 240)
    a21 := 8 * (6936 * n ^ 4 - 25313 * n ^ 3 + 28784 * n ^ 2 - 9934 * n - 240)
    a22 := -8 * (1156 * n ^ 4 - 7208 * n ^ 3 + 10424 * n ^ 2 - 4154 * n + 15) }

-- ============================================================================
-- SECTION 4: SELF-DUAL W(F_4) RG SHELL-COUPLING BRIDGE (THEOREMS 21-24)
-- ============================================================================

/-- Homogenized integer-scaled 2x2 matrix 48 * b^2 * (a^2 + 4b^2)(3a^2 + 4b^2) * Q_RG(a/b). -/
def mat_F4_RG (a b : Int) : Mat2 :=
  { a11 := 3 * a * b * (193 * a ^ 4 + 1284 * a ^ 2 * b ^ 2 + 1536 * b ^ 4)
    a12 := -4 * a * b * (72 * a ^ 4 + 575 * a ^ 2 * b ^ 2 + 764 * b ^ 4)
    a21 := -3 * a ^ 2 * (72 * a ^ 4 + 575 * a ^ 2 * b ^ 2 + 764 * b ^ 4)
    a22 := 4 * (27 * a ^ 6 + 54 * a ^ 5 * b + 315 * a ^ 4 * b ^ 2 + 288 * a ^ 3 * b ^ 3
        + 577 * a ^ 2 * b ^ 4 + 288 * a * b ^ 5 + 148 * b ^ 6) }

end CartanKillingClosureChevalleyRicci


