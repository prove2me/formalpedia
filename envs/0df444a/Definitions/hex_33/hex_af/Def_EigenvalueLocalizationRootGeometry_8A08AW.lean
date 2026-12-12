-- Prove2me | Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
-- name    : EigenvalueLocalizationRootGeometry_8A08AW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T02:59:24.0029+00:00
-- url     : https://prove2.me/theorems/33af8569-0423-5753-901d-848f7de652be
-- title:
--   Core Lean 4 Definitions for Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Tra
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/EigenvalueLocalizationRootGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-3M8AWFEGVQ8A08AW`](https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean (definitions)

/-!
# Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry
Standalone Zero-Mathlib Lean 4.36.0 Formalization (26 Substantive Theorems).

Machine-checked formal certificates for all five main theorems of:
  "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry:
   Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and
   Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds,
   Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace EigenvalueLocalizationRootGeometry

-- ============================================================================
-- Core arithmetic & structural sum/product helpers (every private helper used)
-- ============================================================================

/-- Exact integer absolute value `|x|`. -/
def absInt (x : Int) : Int :=
  if 0 ≤ x then x else -x

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- 0-indexed finite sum `f 0 + f 1 + ... + f (n - 1)` on `Int`. -/
def sum0 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum0 f n + f n

/-- 1-indexed double sum over strict pairs `1 ≤ i < j ≤ n`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

/-- 1-indexed finite product `x 1 * x 2 * ... * x n` on `Int`. -/
def prod1 (x : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prod1 x n * x (n + 1)

/-- 1-indexed product excluding coordinate `idx`. -/
def prodExcept (x : Nat → Int) (idx : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => prodExcept x idx n * (if n + 1 = idx then 1 else x (n + 1))

/-- 1-indexed product excluding two coordinates `i` and `j`. -/
def prodExcept2 (x : Nat → Int) (i j : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => prodExcept2 x i j n * (if n + 1 = i ∨ n + 1 = j then 1 else x (n + 1))

-- ============================================================================
-- SECTION 2: Laguerre-Samuelson-Wolkowicz-Styan Trace & Spread Deficits (Thms 1-6)
-- ============================================================================

-- ============================================================================
-- SECTION 3: Gershgorin, Brauer-Cassini Ovals, Ostrowski Discs & Brualdi
-- 3-Cycle Lemniscates (Theorems 7-11)
-- ============================================================================

/-- Deleted row-sum radius `R_p = ∑_{j ≠ p} |A_{p, j}|` for row `p` of `N × N` matrix `A`. -/
def deletedRowRadius (A : Nat → Nat → Int) (N p : Nat) : Int :=
  sum1 (fun j => if j = p then 0 else absInt (A p j)) N

-- ============================================================================
-- SECTION 4: Mirsky-Bendixson-Hirsch-Henrici Normal-Departure Spread Geometry
-- (Theorems 12-16)
-- ============================================================================

/-- Double 1-indexed matrix sum `∑_{i=1}^N ∑_{j=1}^N f i j`. -/
def matSum (f : Nat → Nat → Int) (N : Nat) : Int :=
  sum1 (fun i => sum1 (fun j => f i j) N) N

-- ============================================================================
-- SECTION 5: Enestrom-Kakeya, Cauchy & Fujiwara Polynomial Zero-Radius Deficits
-- (Theorems 17-21)
-- ============================================================================

/-- Cleared Cauchy radius numerator `q * R_C(p/q) = q + max(p, q)` for `Q_β(z) = z^4 - β z^3 - 1` (`β = p/q ≥ 0`). -/
def cauchyQBetaNum (p q : Int) : Int :=
  q + if p ≤ q then q else p

/-- Cleared fourth-power Fujiwara bound `q^4 * R_F(p/q)^4 = max(16 * p^4, 8 * q^4)` for `Q_β(z) = z^4 - β z^3 - 1`. -/
def fujiwaraQBetaPow4Num (p q : Int) : Int :=
  if 16 * p ^ 4 ≤ 8 * q ^ 4 then 8 * q ^ 4 else 16 * p ^ 4

-- ============================================================================
-- SECTION 6: Companion-Matrix Bridge & Universal Newton-Maclaurin
-- Elementary Symmetric Log-Concavity SOS Deficits (Theorems 22-26)
-- ============================================================================

/-- Frobenius companion matrix `C_P` (1-indexed) for monic polynomial `z^d + a_{d-1} z^{d-1} + ... + a_0`:
    subdiagonal `1`s at `(i, j) = (j + 1, j)` (`1 ≤ j < d`), last column `-a_{i-1}` at `j = d`, and `0` elsewhere. -/
def companionMat (a : Nat → Int) (d i j : Nat) : Int :=
  if j = d then -a (i - 1)
  else if i = j + 1 then 1
  else 0

/-- Triple 3-square cubic Newton sum `a^2*(b - c)^2 + b^2*(c - a)^2 + c^2*(a - b)^2`. -/
def tripleNewtonSOS (a b c : Int) : Int :=
  a ^ 2 * (b - c) ^ 2 + b ^ 2 * (c - a) ^ 2 + c ^ 2 * (a - b) ^ 2

end EigenvalueLocalizationRootGeometry


