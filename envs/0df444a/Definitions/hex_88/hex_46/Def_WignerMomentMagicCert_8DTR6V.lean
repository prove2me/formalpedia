-- Prove2me | Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
-- name    : WignerMomentMagicCert_8DTR6V
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T15:45:55.702755+00:00
-- url     : https://prove2.me/theorems/8846410a-d3d4-56ad-877b-db13194e8e46
-- title:
--   Core Lean 4 Definitions for Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Revers
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WignerMomentMagicCert.lean` ([AIRR.SCIENCE record `ARR-2026-5CA40C20968DTR6V`](https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean (definitions)

/-
Deep Constructive Lean 4.36.0 Formalization (0 sorry, 0 grind, 0 Classical.choice)
Quantitative Hankel-SOS Sum-Negativity Bounds, Exact Blind-Spot Constructions,
and Higher-Order Moment Hierarchies for Discrete Wigner Magic
(strictly advancing Sharma, Chakrabarty, Mukherjee, Mallick, and Maity,
arXiv:2611.34668v1).
-/

namespace WignerMomentMagic

/-- Evaluate a polynomial with integer coefficients at an integer point (Horner form). -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Signed sum of x * q(x)^2 over an arbitrary integer-scaled Wigner list. -/
def sumXPolySq (poly : List Int) : List Int → Int
  | [] => 0
  | x :: xs => x * (evalPoly poly x * evalPoly poly x) + sumXPolySq poly xs

/-- Scaled sum negativity N_scaled(xs) = sum_{x < 0} (-x). -/
def sumNeg : List Int → Int
  | [] => 0
  | x :: xs => (if x < 0 then -x else 0) + sumNeg xs

/-- Scaled L1 norm = sum |x|. -/
def sumAbs : List Int → Int
  | [] => 0
  | x :: xs => (if x < 0 then -x else x) + sumAbs xs

/-- Raw integer sum = sum x. -/
def sumRaw : List Int → Int
  | [] => 0
  | x :: xs => x + sumRaw xs

/-- Exact integer power x^k. -/
def ipowInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * ipowInt x k

/-- Scaled k-th power moment sum x^k. -/
def sumPow (k : Nat) : List Int → Int
  | [] => 0
  | x :: xs => ipowInt x k + sumPow k xs

/-- Positive-part sums (x >= 0). -/
def sumPosPow (k : Nat) : List Int → Int
  | [] => 0
  | x :: xs => (if x < 0 then 0 else ipowInt x k) + sumPosPow k xs

/-- Negative-part magnitude sums (x < 0 -> (-x)^k). -/
def sumNegPow (k : Nat) : List Int → Int
  | [] => 0
  | x :: xs => (if x < 0 then ipowInt (-x) k else 0) + sumNegPow k xs

/-- T08: Exact Cauchy-Schwarz Inequality over Arbitrary Finite Lists. -/
def dotProd : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotProd as bs

def sumSq : List Int → Int
  | [] => 0
  | a :: as => a * a + sumSq as

/-- T09: Universal H_1 PSD Theorem for Nonnegative Distributions via Pairwise Double-Sum SOS. -/
def pairwiseXDiffSq (y : Int) : List Int → Int
  | [] => 0
  | x :: xs => y * x * ((y - x) * (y - x)) + pairwiseXDiffSq y xs

def doubleSumXDiffSq : List Int → List Int → Int
  | [], _ => 0
  | y :: ys, xs => pairwiseXDiffSq y xs + doubleSumXDiffSq ys xs

/-- Helper lemma for positive-part mapping. -/
def clampPos (x : Int) : Int := if x < 0 then 0 else x

/-- Helpers for T12 (Holder k=2 universal inequality). -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- T16: Exact Blind-Spot Witness C09 (D=3, integer-scaled by 8). -/
def bs_d3 : List Int := [8, 8, 2, 2, 2, 2, 2, -1, -1]

/-- T17: Exact Blind-Spot Witness C10 (D=5, integer-scaled by 8). -/
def bs_d5 : List Int :=
  [8, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- T18: Exact Qutrit Strange State Saturation of Theorem 1 (m=1) and Strict B_4 > B_6 Separation. -/
def strange_d3 : List Int := [-6, 3, 3, 3, 3, 3, 3, 3, 3]

/-- T19: Exact Stabilizer State Zero Negativity & Equality in B4 = B6. -/
def stab_d3 : List Int := [1, 1, 1, 0, 0, 0, 0, 0, 0]

/-- T20: Exact Noisy Strange State rho_1(p=1/2) Separation. -/
def rho1_half : List Int := [-4, 5, 5, 5, 5, 5, 5, 5, 5]

end WignerMomentMagic


