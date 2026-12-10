-- Prove2me | Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG
-- name    : ImmanantHermiteWronskian_8279GG
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T07:29:06.833965+00:00
-- url     : https://prove2.me/theorems/2c713e13-0374-5cf1-9fca-fffd9983e2fb
-- title:
--   Core Lean 4 Definitions for Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Imma
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials** (`ARR-2026-0XJ6EWWNAA8279GG`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/ImmanantHermiteWronskian.lean` ([AIRR.SCIENCE record `ARR-2026-0XJ6EWWNAA8279GG`](https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean (definitions)

/-
  ImmanantHermiteWronskian.lean
  Zero-dependency constructive Lean 4.36.0 formalization for:
  "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity,
   and All-Weight Obstructions for Signed Immanant Matching Polynomials"

  Author: Lluis Eriksson (with Google Antigravity)
  Compiler target: Lean 4.36.0 (`lean -DwarningAsError=true`)
  Axiom budget: 0 sorry, 0 Classical.choice, 0 grind (all 30 theorems audited via `#print axioms`).
-/

namespace ImmanantHermiteWronskian

/-! ## Section 1: Zero-Cancellation Frobenius Trivial-Monodromy Positivity Induction (Theorems 1-8) -/

/-- Even Frobenius denominator `2r * (2d + 1 - 2r)` is strictly positive for `1 <= r <= d`. -/
theorem thm02_frobenius_even_denom_pos (d r : Nat) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    0 < 2 * r * (2 * d + 1 - 2 * r) := by
  have h1 : 0 < 2 * r := by omega
  have h2 : 0 < 2 * d + 1 - 2 * r := by omega
  exact Nat.mul_pos h1 h2

/-- Odd Frobenius denominator `(2r + 1) * (2d - 2r)` is strictly positive for `1 <= r <= d - 1`. -/
theorem thm03_frobenius_odd_denom_pos (d r : Nat) (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) :
    0 < (2 * r + 1) * (2 * d - 2 * r) := by
  have h1 : 0 < 2 * r + 1 := by omega
  have h2 : 0 < 2 * d - 2 * r := by omega
  exact Nat.mul_pos h1 h2

/-- Exact positive rational represented by `(num, den : Nat)` with `den > 0`. -/
structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Recursive Frobenius even-index leading coefficient `alpha(d, r) > 0` (`0 <= r <= d`):
    `alpha(d, 0) = 1`, `alpha(d, r+1) = alpha(d, r) / (2(r+1)(2d + 1 - 2(r+1)))`. -/
def frobAlpha (d : Nat) : Nat → PosRat
  | 0 => ⟨1, 1, by omega⟩
  | r + 1 =>
    let prev := frobAlpha d r
    let step := if r + 1 ≤ d then 2 * (r + 1) * (2 * d + 1 - 2 * (r + 1)) else 1
    have hstep : 0 < step := by
      dsimp [step]
      split
      · rename_i hle
        exact thm02_frobenius_even_denom_pos d (r + 1) (by omega) hle
      · omega
    ⟨prev.num, prev.den * step, Nat.mul_pos prev.den_pos hstep⟩

/-- Recursive Frobenius odd-index leading coefficient `beta(d, r)` (`0 <= r <= d - 1`):
    `beta(d, 0) = 0`, `beta(d, r+1) = (beta(d, r) + alpha(d, r)) / ((2r + 3)(2d - 2(r+1)))`. -/
def frobBeta (d : Nat) : Nat → PosRat
  | 0 => ⟨0, 1, by omega⟩
  | r + 1 =>
    let bPrev := frobBeta d r
    let aPrev := frobAlpha d r
    let sumNum := bPrev.num * aPrev.den + aPrev.num * bPrev.den
    let sumDen := bPrev.den * aPrev.den
    let step := if r + 2 ≤ d then (2 * (r + 1) + 1) * (2 * d - 2 * (r + 1)) else 1
    have hstep : 0 < step := by
      dsimp [step]
      split
      · rename_i hle
        exact thm03_frobenius_odd_denom_pos d (r + 1) (by omega) hle
      · omega
    ⟨sumNum, sumDen * step, Nat.mul_pos (Nat.mul_pos bPrev.den_pos aPrev.den_pos) hstep⟩

/-! ## Section 2: Weighted Calogero-Moser Strict Convexity & Equilibrium (Theorems 9-15) -/

/-- Weighted confining quadratic form over a list of positive masses is nonnegative. -/
def weightedSqSum : List (Nat × Int) → Int
  | [] => 0
  | (m, x) :: rest => (m : Int) * (x * x) + weightedSqSum rest

/-! ## Section 3: Strict Content-Minimum Uniqueness Theorem for `lambda_{r,v}` (Theorems 16-20) -/

/-- Sum of contents of a single row of length `L` at 0-based row index `i`:
    `sum_{j=0}^{L-1} (j - i) = L(L-1)/2 - L*i`, scaled by 2 to stay exact in `Int`. -/
def twoRowContent (i L : Nat) : Int :=
  (L : Int) * ((L : Int) - 1) - 2 * (L : Int) * (i : Int)

/-- `2 * C_1(delta_r)` for the staircase `delta_r = (r, r-1, ..., 1)`. -/
def twoStaircaseC1 : Nat → Int
  | 0 => 0
  | r + 1 => twoRowContent 0 (r + 1) + twoStaircaseC1_shifted 1 r
where
  twoStaircaseC1_shifted (i : Nat) : Nat → Int
    | 0 => 0
    | k + 1 => twoRowContent i (k + 1) + twoStaircaseC1_shifted (i + 1) k

/-- Exact content sum of staircase-plus-vertical-tail `lambda_{r,v}`:
    adding `v` vertical dominoes to column 1 of `delta_r` yields `C_1(lambda_{r,v}) = -v(2r + 2v - 1)`. -/
def tailContentSum (r : Nat) : Nat → Int
  | 0 => 0
  | v + 1 => tailContentSum r v - ((r + 2 * v : Nat) : Int) - ((r + 2 * v + 1 : Nat) : Int)

/-! ## Section 4: Universal Reciprocal Root-Sum & Alternating Column-Gap Obstructions (Theorems 21-26) -/

/-- Alternating column-length sum `Lambda(mu') = mu'_1 - mu'_2 + mu'_3 - ...`
    satisfies `sum(mu') - Lambda(mu') = 2 * sum_even(mu')`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def evenPosSum : List Nat → Nat
  | [] => 0
  | [_] => 0
  | _ :: y :: rest => y + evenPosSum rest

def altSignedSum : List Nat → Int
  | [] => 0
  | x :: xs => (x : Int) - altSignedSum xs

/-! ## Section 5: Schur Irreducibility Degree Separation & `w <= 16` Census Totals (Theorems 27-30) -/

end ImmanantHermiteWronskian

/-! ## Complete Axiom Audit (All 30 Theorems) -/


