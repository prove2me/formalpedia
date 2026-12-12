-- Prove2me | Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
-- name    : MatroidHStarCore_8JKS0W
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T04:29:34.357127+00:00
-- url     : https://prove2.me/theorems/27cddb51-5626-5184-9a71-b3ac44e0c1a0
-- title:
--   Core Lean 4 Definitions for Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n}
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MatroidHStarCore.lean` ([AIRR.SCIENCE record `ARR-2026-74QH2Q65AJ8JKS0W`](https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean (definitions)

/-
  MatroidHStarCore.lean
  Standalone Mathlib-free Lean 4.36.0 formalization of the algebraic,
  combinatorial, Bernstein-positivity, affine sign-preservation, and
  ultra-log-concavity transfer cores for Frontier F16:

    "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher
     Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Sparse Paving Matroids"

  Zero sorry, zero grind, zero custom axioms; compiles cleanly under
  `lake build` with `-DwarningAsError=true`.
-/

namespace MatroidHStarCore

/-! ## Helper Lemmas over `Int` -/

/-! ## Section 1. Exact Degree, Interior-Point Feasibility, and Johnson Bound -/

/-- Ceiling division `ceil(n / k)` for natural numbers. -/
def ceilDiv (n k : Nat) : Nat := (n + k - 1) / k

/-- Exact degree `d(k, n) = n - ceil(n / k)` of `h*(Delta_{k,n}; z)` for `2 <= k <= n/2`. -/
def hstarDeg (k n : Nat) : Nat := n - ceilDiv n k

/-- Exact binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-! ## Section 2. Exact Cyclotomic Factorizations (k = 3, 4, 5) & Constant Enclosures -/

/-! ## Section 3. Palindromic Quartic Base Case (k = 3, n = 6, lambda <= 4) -/

/-! ## Section 4. Affine Linearity Sign-Preservation Theorem -/

/-! ## Section 5. Universal Bernstein-Basis Nonnegativity & All 8 Certificates (k = 4, 5) -/

/-- Homogeneous polynomial evaluation `sum_{i=0}^{D} p[i] * x^i * s^{D - i}`. -/
def evalHomog (D : Nat) (p : List Int) (x s : Int) : Int :=
  (List.range (D + 1)).foldl
    (fun acc i => acc + p.getD i 0 * x ^ i * s ^ (D - i)) 0

/-- Bernstein-weighted homogeneous evaluation `sum_{j=0}^{D} B[j] * x^j * y^{D - j}`. -/
def evalBernstein (D : Nat) (B : List Int) (x y : Int) : Int :=
  (List.range (D + 1)).foldl
    (fun acc j => acc + B.getD j 0 * x ^ j * y ^ (D - j)) 0

/-- Exact integer Bernstein weights `B_j = sum_{i=0}^{j} p_i * binom(D - i, j - i)`. -/
def bernsteinWeights (D : Nat) (p : List Int) : List Int :=
  (List.range (D + 1)).map fun j =>
    (List.range (j + 1)).foldl
      (fun acc i => acc + p.getD i 0 * (binom (D - i) (j - i) : Int)) 0

/-- Recursive sum over `0 .. n-1` (helper for clean inductive proofs). -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-! ### Explicit Scaled Integer Polynomials & Machine-Verified Bernstein Certificates (All 8 Cases) -/

def poly_k4_s3_u_le_1 : List Int :=
  [0, 0, 0, 94164, -126000, 0, -7224, 0, 126000, -84000]

def poly_k4_s3_u_le_1_8 : List Int :=
  [0, 0, 0, 9354240, -10080000, 0, 865116, 0, 630000, -299250]

def poly_k4_s3_u_ge_1 : List Int :=
  [28000, 0, -84000, 79184, -84000, 118776, -56000, 0, 0]

def poly_k5_s4_u_le_1 : List Int :=
  [0, 0, 0, 0, 4427280, -5603400, 0, 0, -756360, 0, 3960000, 0, -1980000]

def poly_k5_s4_u_le_1_16 : List Int :=
  [0, 0, 0, 0, 243302400, -224136000, 0, 0, 7430940, 0, 4950000, 0, -1051875]

def poly_k5_s4_u_ge_1 : List Int :=
  [630000, 0, -1260000, 0, 1019340, -1782900, 2038680, 0, -630000, 0, 0]

def poly_k5_s3_u_le_1 : List Int :=
  [0, 0, 0, 1373400, 0, -6300000, 7970760, 0, 0, -8820000, 6300000]

def poly_k5_s3_u_ge_1 : List Int :=
  [0, 0, 0, 2038680, -1260000, -1260000, -1260000, 2038680, 0, 0, 0]

/-! ## Section 6. Monotone Decay Exponent Gaps (a > r for All Lower & CH Terms) -/

/-! ## Section 6b. Exact I_3 Exponential Step-Ratio Monotonicity Core (k = 4, 5) -/

/-! ## Section 7. Universal h*-Ultra-Log-Concavity Transfer Theorem (Theorem 5.1(b)) -/

end MatroidHStarCore


