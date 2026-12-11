-- Prove2me | Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
-- name    : OV96CompoundAdjugateResistanceImmanant_9A8TP6
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T20:11:39.832534+00:00
-- url     : https://prove2.me/theorems/e720d27f-4f8a-58dd-b353-3e0f2b7cfe19
-- title:
--   Core Lean 4 Definitions for Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermi
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional Top Hermite-Biehler Positivity** (`ARR-2026-5VQKAX70R19A8TP6`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OV96CompoundAdjugateResistanceImmanant.lean` ([AIRR.SCIENCE record `ARR-2026-5VQKAX70R19A8TP6`](https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean (definitions)

/-!
# OV-96 (ARR-2026-5VQKAX70R19A8TP6):
Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Heyfron
and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional
Top Hermite-Biehler Positivity.

Zero-import standalone Lean 4.36.0 formalization (0 sorry, 0 Classical.choice).
-/

namespace OV96

/-! ## Section 1: Constructive Integer & List Inequalities (Zero Imports) -/

/-- Helper: general list product of integers >= 1 is >= 1 (eigenvalue core of
    Loewner monotonicity of the adjugate map: det(W) W^{-1} >= I for W >= I). -/
def prodList : List Int → Int
  | [] => 1
  | x :: xs => x * prodList xs

def allGeOne : List Int → Prop
  | [] => True
  | x :: xs => (1 ≤ x) ∧ allGeOne xs

/-- Removing index k from a list of eigenvalues >= 1 leaves product >= 1,
    directly certifying every eigenvalue prod_{q != p} mu_q >= 1 of det(W) W^{-1}. -/
def eraseAt : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: eraseAt k xs

/-- Constructive general Cauchy-Schwarz inequality over arbitrary finite lists
    of integer pairs (u_i, v_i): (sum u_i^2) * (sum v_i^2) >= (sum u_i v_i)^2. -/
def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (u, _) :: tl => u * u + sumSqFst tl

def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, v) :: tl => v * v + sumSqSnd tl

def sumDot : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: tl => u * v + sumDot tl

/-! ## Section 2: Exact All-n Binomial Identities for Theorem 1 -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-! ## Section 3: Exact Polynomial Engine (6-Variable) & All-n Algebraic Identities -/

/-! ## Section 4: Exact Algebraic Identities for Theorem 2 & Theorem 3 -/

end OV96


