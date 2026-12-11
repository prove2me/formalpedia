-- Prove2me | Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
-- name    : ReinhartNormalizedDistanceLaplacianCore_8JDTRK
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T00:34:08.703185+00:00
-- url     : https://prove2.me/theorems/3495096a-ad75-5e36-8759-df093334fe06
-- title:
--   Core Lean 4 Definitions for The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bound
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability** (`ARR-2026-0XPTDFT8VJ8JDTRK`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` ([AIRR.SCIENCE record `ARR-2026-0XPTDFT8VJ8JDTRK`](https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean (definitions)

/-!
  ReinhartNormalizedDistanceLaplacianCore.lean
  Standalone Mathlib-free constructive Lean 4.36.0 auxiliary core for
  Frontier F47 (ARR-2026-0XPTDFT8VJ8JDTRK):
  "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance
   Laplacian Spectral Radius Conjecture, Sharp Aspect-Ratio Bounds, and
   Quantitative KPK Stability"

  Mechanized scope (16 public theorems, strictly constructive: 0 sorry,
  0 Classical.choice, 0 Lean.ofReduceBool, -DwarningAsError=true):
    - Theorem 1.1 pointwise two-branch aspect-ratio inequality (Thms 1-3)
    - List pairwise-product identity & D=1 exact K_n equality (Thms 4-6)
    - Theorem 1.2/1.3 harmonic bridge completion, symmetrized AM-HM stability,
      exact discrete bridge sums, AM-GM 4/sqrt(3) law, simultaneous cluster &
      bridge-length stability factorization, and b_max <= 2*eps bound (Thms 7-13)
    - Exact zero-axiom decide certificates for n=6 lollipop vs path separation,
      4/sqrt(3) decimal bracket, and imbalance contradiction (Thms 14-16).
-/

namespace ReinhartNDL

-- =========================================================================
-- Part 1: Theorem 1.1 (Exact Aspect-Ratio / Diameter-D Pointwise Law)
-- =========================================================================

/-- Recursive list sum, sum of squares, and unordered pairwise product sum. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSqSum : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSqSum xs

def pairwiseProdSum : List Int → Int
  | [] => 0
  | x :: xs => x * listSum xs + pairwiseProdSum xs

-- =========================================================================
-- Part 2: Theorem 1.2 & Theorem 1.3 (Harmonic Bridge, Symmetrized AM-HM,
--         Discrete Sums, AM-GM 4/sqrt(3) Law, and Quantitative Stability)
-- =========================================================================

/-- Discrete bridge weight sum sum_{j=0}^{m-1} j * (m - j) over Nat. -/
def bridgeWeightSum (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bridgeWeightSum m k + k * (m - k)

/-- Helper: sum_{k=0}^{n-1} k = n * (n - 1) / 2, cleared as 2 * sum = n * (n - 1). -/
def sumNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat n + n

def sumSqNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumSqNat n + n * n

/-- Discrete linear-profile square sum sum_{j=0}^{n-1} (p - 2*j)^2 over Int. -/
def linearProfileSqSum (p : Int) : Nat → Int
  | 0 => 0
  | k + 1 => linearProfileSqSum p k + (p - 2 * (k : Int)) * (p - 2 * (k : Int))

-- =========================================================================
-- Part 3: Zero-Axiom Kernel Decide Certificates (Theorems 14-16)
-- =========================================================================

end ReinhartNDL


