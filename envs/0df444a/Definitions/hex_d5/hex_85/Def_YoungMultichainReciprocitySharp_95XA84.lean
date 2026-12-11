-- Prove2me | Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
-- name    : YoungMultichainReciprocitySharp_95XA84
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T19:41:33.264631+00:00
-- url     : https://prove2.me/theorems/d585bb99-e6ef-59c9-8979-434c920a81c3
-- title:
--   Core Lean 4 Definitions for Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellation for Multichains in Young's Lattice** (`ARR-2026-5FS49E2Y3J95XA84`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/YoungMultichainReciprocitySharp.lean` ([AIRR.SCIENCE record `ARR-2026-5FS49E2Y3J95XA84`](https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean (definitions)

/-
  YoungMultichainReciprocity.lean
  Zero-dependency Lean 4.36.0 formalization for Contribution #58 (OPP-2026-12-01-66, Sweep #50):
  Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity,
  Closed-Form Second-Order Asymptotics, and Universal k = 2 Parity-Pole Cancellation
  for Multichains in Young's Lattice (resolving Questions 1 & 2 of Jan Snellman, arXiv:2611.37603).

  Trust guarantees:
  - Zero external imports (pure Lean 4.36.0 kernel)
  - -DwarningAsError=true, 0 sorry, 0 warnings, 0 Classical.choice
-/

namespace YoungMultichainReciprocity

-- ============================================================================
-- Section 0: Core Binomial Coefficients & Constructive Identities
-- ============================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

-- ============================================================================
-- Section 1: Theorem 1 — Binomial-Laplace Telescoping Proof of B_2^(m) = C(2m,m)/4^m
--            and Zero-Axiom Verification of Snellman Table 1 (k = 2, 3, 4)
-- ============================================================================

/-- Weighted half-binomial sum S(m) = sum_{j=0}^{m-1} C(m - 1 + j, j) * 2^(m - 1 - j). -/
def halfBinomSumAux (m : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => halfBinomSumAux m t + choose (m - 1 + t) t * 2 ^ (m - 1 - t)

def halfBinomSum (m : Nat) : Nat := halfBinomSumAux m m

/-- Shifted partial sum needed for Pascal splitting:
    T(m, s) = sum_{j=0}^{s-1} C(m + j, j) * 2^(m - j). -/
def shiftSumAux (m : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => shiftSumAux m t + choose (m + t) t * 2 ^ (m - t)

-- ============================================================================
-- Section 2: Theorem 2 — Universal Staircase-Shift Bijection & Reciprocity Exponent
-- ============================================================================

/-- Staircase shift on the m x k rectangle: phi(i, j) = (m - 1 - i) + (k - 1 - j) + 1. -/
def staircaseShift (m k i j : Nat) : Nat :=
  (m - 1 - i) + (k - 1 - j) + 1

/-- Sum of staircase shifts along the first row (i = 0, j = 0 .. k-1). -/
def firstRowShiftSum (m k : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => firstRowShiftSum m k s + staircaseShift m k 0 s

-- ============================================================================
-- Section 3: Theorem 3 — Universal Second-Order Asymptotics beta_k^(m) (Question 2)
-- ============================================================================

/-- 4 * beta_k^(m) = k * ((m*k - 1) * (2*m + k - 1) - (k - 1) * (k - 3)) over Int. -/
def fourBeta (k m : Int) : Int :=
  k * ((m * k - 1) * (2 * m + k - 1) - (k - 1) * (k - 3))

-- ============================================================================
-- Section 4: Theorem 4 — Universal k = 2 Parity-Pole Cancellation Law &
--            Exact All-n Closed-Form Quasipolynomial for A_{2,n}^(2)
-- ============================================================================

/-- Exact discrete count of intervals below a 2-part partition (a, b) with a >= b >= 1
    from the 2x2 Kreweras determinant: (a + 1)*(b + 1) - b*(b + 1)/2.
    Doubled to avoid division: 2 * count(a, b) = 2*(a + 1)*(b + 1) - b*(b + 1) = (b + 1)*(2*a - b + 2). -/
def twoCountInterval (a b : Nat) : Nat :=
  (b + 1) * (2 * a + 2 - b)

/-- Sum of 2 * #[empty, (n - b, b)] over b = 1 .. q (i.e. 2 * C_{2, n}^(2) when q = floor(n/2)). -/
def twoC2m2 (n : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => twoC2m2 n q + twoCountInterval (n - (q + 1)) (q + 1)

/-- Exact 12-scaled 2x2 Kreweras determinant for m = 3 below (n - b, b):
    12 * (C(n-b+2, 2)*C(b+2, 2) - (n-b+2)*C(b+2, 3)) = (n - b + 2)*(b + 2)*(b + 1)*(3*n + 3 - 5*b). -/
def twelveCountM3 (n b : Int) : Int :=
  (n - b + 2) * (b + 2) * (b + 1) * (3 * n + 3 - 5 * b)

def twelveC2m3 (n : Int) : Nat → Int
  | 0 => 0
  | q + 1 => twelveC2m3 n q + twelveCountM3 n (q + 1 : Int)

def m3Poly (n q : Int) : Int :=
  (q * q * q + 6 * q * q + 11 * q) * (n * n)
  - (2 * q * q * q * q + 9 * q * q * q + 4 * q * q - 21 * q) * n
  + (q * q * q * q * q + 3 * q * q * q * q - 5 * q * q * q - 15 * q * q + 4 * q)

-- ============================================================================
-- Section 5: Zero-Axiom Executable Certificates for Snellman Table 1 (k = 3)
-- ============================================================================

/-- Exact integer-scaled 3x3 binomial-Laplace sum (multiplied by 2^(3m) * 3^(3m))
    computing B_3^(m) via our 6-term determinantal Laplace formula. -/
def laplace3Term (d1 d2 d3 scale2 scale3 : Nat) : Nat :=
  (List.range (d1 + 1)).foldl (fun acc j =>
    let D2 := d2 + j
    let c1 := choose D2 j
    let inner := (List.range (D2 + 1)).foldl (fun acc2 l =>
      let D3 := d3 + l
      let c2 := choose D3 l
      let p2 := 2 ^ (scale2 - (D2 - l + 1))
      let p3 := 3 ^ (scale3 - (D3 + 1))
      acc2 + c2 * p2 * p3
    ) 0
    acc + c1 * inner
  ) 0

def B3Scaled (m : Nat) : Int :=
  let s2 := 3 * m + 2
  let s3 := 3 * m + 2
  let t := fun (a b c : Int) =>
    if a < 0 || b < 0 || c < 0 then (0 : Int)
    else (laplace3Term a.toNat b.toNat c.toNat s2 s3 : Int)
  let mm : Int := (m : Int) - 1
  -- All 6 permutations of (0, 1, 2): d_r = m - 1 + r - sigma(r)
  t mm mm mm
  - t mm (mm - 1) (mm + 1)
  - t (mm - 1) (mm + 1) mm
  + t (mm - 1) (mm - 1) (mm + 2)
  + t (mm - 2) (mm + 1) (mm + 1)
  - t (mm - 2) mm (mm + 2)

end YoungMultichainReciprocity

-- Complete Axiom Audit across all 13 headline theorems (0 Classical.choice!)


