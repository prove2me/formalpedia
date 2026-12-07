-- Prove2me | Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
-- name    : UnionClosedWojcik
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-07T18:06:06.44057+00:00
-- url     : https://prove2.me/theorems/feb62a8e-405f-5671-bd46-b57721f0a9ce
-- title:
--   Wójcik Union-Closed Core Definitions (`popcount`, `sBin`, Power-of-Two Lists, and Fiber-Cap Witnesses)
-- statement:
--   Core constructive definitions for the exact closed-form determination of Wójcik's union-closed local frequency constant $s_r = \min_{0 \le t \le r-1} \frac{r + t \cdot 2^{t-1}}{r(2^t + 1)}$ for all $r \ge 1$.
--
--   This definition bundle provides: (1) exact binary popcount `popcount : Nat -> Nat` and cumulative binary weight sum `sBin n` $= \sum_{j=0}^{n-1} \mathrm{popcount}(j)$; (2) finite-list exponent and power-of-two aggregators `sumExp` and `sumPow2`; (3) the doubled subcube numerator `subcubeNum2 r t` $= 2r + t \cdot 2^t$; and (4) the exact rational root-witness verifier `checkTDWitness t d k p q` together with the complete 52-pair certificate table `smallTWitnesses` covering all small $(t, d)$ cases ($3 \le t \le 8$).
--
--   **Formalization Note** Standalone zero-Mathlib Lean 4 definitions extracted by skeleton subtraction from `src/lean/UnionClosedWojcikCore.lean` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean (definitions)

/-!
# UnionClosedWojcikCore — Standalone Mathlib-Free Lean 4.36.0 Verification Core

Frontier F19: Exact Closed-Form Determination of Wójcik's Union-Closed Local
Frequency Constant `s_r` for All `r >= 1` via Logarithm-Free Top-Isolated
Reimer Packing and Universal Fiber-Cap Bounds.

Strictly constructive (`propext` and `Quot.sound` only across ALL public
theorems; verified exhaustively via `#print axioms`), 0 `sorry`, 0 `grind`,
compiles under `warningAsError = true`.
-/

namespace UnionClosedWojcik

/-! ## 1. Binary Popcount Sum `sBin` and Hart's Exact Inequality (1976) -/

/-- Exact popcount of a natural number via recursion on division by 2. -/
def popcount : Nat → Nat
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + popcount ((n + 1) / 2)

/-- Exact binary weight sum `S_bin(n) = sum_{j=0}^{n-1} popcount(j)`. -/
def sBin : Nat → Nat
  | 0 => 0
  | n + 1 => sBin n + popcount n

/-! ## 2. Exact Integer Power-of-Two Packing Lemma (Theorem 2.1(a)) -/

/-- Sum of exponents and sum of powers of 2 over a finite list of nonnegative integers. -/
def sumExp : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumExp ds

def sumPow2 : List Nat → Nat
  | [] => 0
  | d :: ds => 2 ^ d + sumPow2 ds

/-! ## 3. Four-Line Inductive Binary-Weight Chord Theorem (Theorem 2.1(d)) -/

/-! ## 4. Exact Unimodality of the Subcube Family Ratio `f_r(t)` -/

/-- Exact doubled numerator `2 * (r + t * 2^(t-1)) = 2 * r + t * 2^t`. -/
def subcubeNum2 (r t : Nat) : Nat := 2 * r + t * 2 ^ t

/-! ## 5. Exact Closure of `m = 2^t - 1` (Direct Reimer, `d = 1` Both Regimes, & Large `d`) -/

/-! ## 6. Zero-Float Root-Certified Fiber-Cap Closure for `t in {3, 4, 5, 6, 7, 8}` -/

/-- Exact rational root-witness Fiber-Cap + Reimer certificate for `(t, d)` with `(k, p, q)`. -/
def checkTDWitness (t d k p q : Nat) : Bool :=
  let m0 := 2 ^ t - d
  let target := t * 2 ^ (t - 1) - (t + 1) / 2
  let needR := target - (d - 1) * (1 + k)
  decide (1 ≤ m0) && decide (1 ≤ p) && decide (1 ≤ k) &&
    decide (d * 2 ^ (k - 1) < m0) &&
    decide (2 * (needR - 1) * p ≤ q * m0) &&
    decide (2 ^ q < m0 ^ p)

/-- Complete root-witness certificate list covering ALL 52 small `(t, d)` pairs needed by
    Theorem 3.2: `t = 3 (d = 2)`, `t = 4 (d = 2..4)`, `t = 5 (d = 2..10)`, `t = 6 (d = 2..12)`,
    `t = 7 (d = 2..14)`, and `t = 8 (d = 2..16)`. Max `p = 26`, max `q = 207 < 256`! -/
def smallTWitnesses : List (Nat × Nat × Nat × Nat × Nat) := [
  (3, 2, 2, 1, 2), (4, 2, 3, 3, 11), (4, 3, 3, 2, 7), (4, 4, 2, 2, 7), (5, 2, 4, 4, 19),
  (5, 3, 4, 3, 14), (5, 4, 3, 3, 14), (5, 5, 3, 2, 9), (5, 6, 3, 2, 9), (5, 7, 2, 14, 65),
  (5, 8, 2, 12, 55), (5, 9, 2, 23, 104), (5, 10, 2, 11, 49), (6, 2, 5, 8, 47), (6, 3, 5, 5, 29),
  (6, 4, 4, 5, 29), (6, 5, 4, 4, 23), (6, 6, 4, 3, 17), (6, 7, 4, 3, 17), (6, 8, 3, 4, 23),
  (6, 9, 3, 4, 23), (6, 10, 3, 3, 17), (6, 11, 3, 3, 17), (6, 12, 3, 3, 17), (7, 2, 6, 13, 90),
  (7, 3, 6, 8, 55), (7, 4, 5, 7, 48), (7, 5, 5, 6, 41), (7, 6, 5, 5, 34), (7, 7, 5, 4, 27),
  (7, 8, 4, 5, 34), (7, 9, 4, 5, 34), (7, 10, 4, 4, 27), (7, 11, 4, 4, 27), (7, 12, 4, 4, 27),
  (7, 13, 4, 3, 20), (7, 14, 4, 3, 20), (8, 2, 7, 26, 207), (8, 3, 7, 15, 119), (8, 4, 6, 13, 103),
  (8, 5, 6, 10, 79), (8, 6, 6, 8, 63), (8, 7, 6, 7, 55), (8, 8, 5, 9, 71), (8, 9, 5, 8, 63),
  (8, 10, 5, 7, 55), (8, 11, 5, 6, 47), (8, 12, 5, 6, 47), (8, 13, 5, 5, 39), (8, 14, 5, 5, 39),
  (8, 15, 5, 5, 39), (8, 16, 4, 8, 63)
]

/-! ## 7. Poonen Fiber Averaging Theorem & Exact Local Values `s_1 .. s_10` -/

end UnionClosedWojcik

-- Exhaustive axiom hygiene audit across ALL 29 public theorems (strictly constructive: subsets of {propext, Quot.sound} only):


