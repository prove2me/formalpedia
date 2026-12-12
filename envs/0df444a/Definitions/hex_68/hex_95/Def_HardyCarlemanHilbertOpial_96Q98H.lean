-- Prove2me | Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
-- name    : HardyCarlemanHilbertOpial_96Q98H
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T10:23:21.931369+00:00
-- url     : https://prove2.me/theorems/6895debb-4d2d-5e6c-9860-d0124b8483ae
-- title:
--   Core Lean 4 Definitions for Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Defi
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HardyCarlemanHilbertOpial.lean` ([AIRR.SCIENCE record `ARR-2026-6MNXQW8YX096Q98H`](https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean (definitions)

/-!
# Exact Discrete-to-Integral Inequality Geometry (Standalone Zero-Mathlib Lean 4.36.0)

Machine-checked formal certificates for all five main theorems of:
  "Exact Discrete-to-Integral Inequality Geometry:
   Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit
   Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp
   Even/Odd Two-Endpoint Discrete Opial Inequalities"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace HardyCarlemanHilbertOpial

-- ============================================================================
-- Core arithmetic helpers (every private helper is actively used below)
-- ============================================================================

/-- Standard factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient C(n, k) on Nat. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Odd double factorial `(2n - 1)!! = ∏_{j=1}^n (2j - 1)` on Int (`oddFact 0 = 1`). -/
def oddFact : Nat → Int
  | 0 => 1
  | n + 1 => (2 * (n : Int) + 1) * oddFact n

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- Double sum `∑_{1 ≤ i < j ≤ n} g i j` on `Int`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

/-- Exact rational pair `(num, den)` over `Int` with defensive nonzero-denominator equality
    for kernel-fast `decide` matrix checks. -/
def fadd (a b : Int × Int) : Int × Int := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def fmul (a b : Int × Int) : Int × Int := (a.1 * b.1, a.2 * b.2)

def feq (a b : Int × Int) : Bool := (a.2 != 0) && (b.2 != 0) && (a.1 * b.2 == b.1 * a.2)

def checkMatInvFrac (N : Nat) (M Minv : Nat → Nat → Int × Int) : Bool :=
  (List.range N).all fun i0 =>
    let i := i0 + 1
    (List.range N).all fun j0 =>
      let j := j0 + 1
      let s := (List.range N).foldl (fun acc k0 => fadd acc (fmul (Minv i (k0 + 1)) (M (k0 + 1) j))) (0, 1)
      feq s (if i = j then (1, 1) else (0, 1))

/-- Remove the `idx`-th element from a list (pure structural recursion for kernel `decide`). -/
def removeAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: removeAt k xs

/-- Exact structural cofactor determinant of an integer matrix `M : Nat → Nat → Int`. -/
def detIntAux (M : Nat → Nat → Int) : List Nat → List Nat → Int
  | [], _ => 1
  | r :: rs, cols =>
    (List.range cols.length).foldl
      (fun acc idx =>
        let c := cols.getD idx 0
        let sub := detIntAux M rs (removeAt idx cols)
        let term := M r c * sub
        if idx % 2 = 0 then acc + term else acc - term)
      0

def detInt (N : Nat) (M : Nat → Nat → Int) : Int :=
  let idxs := (List.range N).map (· + 1)
  detIntAux M idxs idxs

-- ============================================================================
-- SECTION 2: Carleman-Redheffer & Sharp (1+1/x)^x Continued-Fraction Pade Envelope
-- (Theorems 1-5)
-- ============================================================================

/-- Numerator of the cumulative Carleman-Redheffer product `∏_{k=1}^n k * (k+1)^k`. -/
def carlemanNumProd : Nat → Nat
  | 0 => 1
  | n + 1 => carlemanNumProd n * ((n + 1) * (n + 2) ^ (n + 1))

/-- Denominator of the cumulative Carleman-Redheffer product `∏_{k=1}^n k^k`. -/
def carlemanDenProd : Nat → Nat
  | 0 => 1
  | n + 1 => carlemanDenProd n * (n + 1) ^ (n + 1)

/-- Exact Redheffer telescoping tail sum `∑_{j=0}^{m-1} 1 / ((k + j) * (k + j + 1))`
    represented as an exact unreduced integer fraction `(num, den)`. -/
def redhefferFracTail (k : Nat) : Nat → Int × Int
  | 0 => (0, 1)
  | m + 1 =>
    let prev := redhefferFracTail k m
    let d : Int := ((k + m : Nat) : Int) * ((k + m + 1 : Nat) : Int)
    (prev.1 * d + prev.2, prev.2 * d)

-- ============================================================================
-- SECTION 3: Exact Finite-N Discrete Hardy L^2 Deficit Identity, Forward Wallis
-- Extremal & Dual Hardy-Copson Tridiagonal-Inverse Gram Matrices (Theorems 6-12)
-- ============================================================================

/-- Exact denominator-free scaled finite-N Hardy deficit sum `oddFact N * RHS(N)`. -/
def hardyScaledRHS (t : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    (2 * (n : Int) + 1) * hardyScaledRHS t n
      + oddFact n * (t (n + 1) ^ 2
          + 2 * (n : Int) * ((2 * (n : Int) + 1) * t n - 2 * ((n : Int) + 1) * t (n + 1)) ^ 2)

/-- Forward Wallis integer sequence scaled by `2^N * N!`:
    `forwardWallisScaled N n = (2n - 1)!! / (2n)!! * (2^N * N!)`, satisfying `(2n-1) t_{n-1} = 2n t_n`. -/
def forwardWallisScaled (N : Nat) (n : Nat) : Int :=
  oddFact n * ((2 : Int) ^ (N - n) * ((fact N / fact n : Nat) : Int))

/-- Hardy Gram matrix `A^(N) = C_N^T C_N`, entry `(i, j) = ∑_{k = max(i,j)}^N 1/k^2` (1-indexed). -/
def hardyGramFrac (N i j : Nat) : Int × Int :=
  let m := if i ≤ j then j else i
  (List.range (N + 1 - m)).foldl
    (fun acc r => fadd acc (1, ((m + r : Nat) : Int) * ((m + r : Nat) : Int))) (0, 1)

/-- Exact integer symmetric tridiagonal inverse `(A^(N))^{-1}`:
    diagonal `k^2 + (k-1)^2 = 2k^2 - 2k + 1` (zero boundary exception!), off-diagonal `-k^2`. -/
def hardyInvFrac (i j : Nat) : Int × Int :=
  if i = j then (2 * (i : Int) * (i : Int) - 2 * (i : Int) + 1, 1)
  else if i + 1 = j then (-((i : Int) * (i : Int)), 1)
  else if j + 1 = i then (-((j : Int) * (j : Int)), 1)
  else (0, 1)

/-- Dual Copson Gram matrix `B^(N) = C_N C_N^T`, entry `(i, j) = 1 / max(i, j)` (1-indexed). -/
def copsonGramFrac (i j : Nat) : Int × Int :=
  (1, ((if i ≤ j then j else i : Nat) : Int))

/-- Exact integer symmetric tridiagonal inverse `(B^(N))^{-1}`:
    diagonal `2k^2` for `k < N`, `N^2` for `k = N`, off-diagonal `-k(k+1)`. -/
def copsonInvFrac (N i j : Nat) : Int × Int :=
  if i = j then
    if i = N then ((N : Int) * (N : Int), 1) else (2 * (i : Int) * (i : Int), 1)
  else if i + 1 = j then (-((i : Int) * ((i : Int) + 1)), 1)
  else if j + 1 = i then (-((j : Int) * ((j : Int) + 1)), 1)
  else (0, 1)

-- ============================================================================
-- SECTION 4: Exact Finite-N Discrete Copson Dual L^2 Deficit Identity &
-- Reciprocal Wallis Extremal (Theorems 13-16)
-- ============================================================================

/-- Exact denominator-free scaled finite-N Copson deficit sum `oddFact (N + 1) * RHS(N)`. -/
def copsonScaledRHS (T : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    (2 * (n : Int) + 3) * copsonScaledRHS T n
      + oddFact (n + 1) * (T (n + 1) ^ 2
          + 2 * ((n : Int) + 1) *
              ((2 * ((n : Int) + 1) + 1) * T (n + 2) - 2 * ((n : Int) + 1) * T (n + 1)) ^ 2)

/-- Even double factorial `(2n)!! = 2^n * n!` on Int. -/
def evenFact : Nat → Int
  | 0 => 1
  | n + 1 => 2 * ((n : Int) + 1) * evenFact n

/-- Reciprocal Wallis integer sequence scaled by `(2N - 1)!!`:
    `recipWallisScaled N k = (2k - 2)!! / (2k - 1)!! * (2N - 1)!!`,
    satisfying `(2k + 1) * T_{k+1} = 2k * T_k`. -/
def recipWallisScaled (N k : Nat) : Int :=
  if k = 0 then 0 else evenFact (k - 1) * (oddFact N / oddFact k)

-- ============================================================================
-- SECTION 5: Hilbert Matrix Schur-Midpoint Convexity Deficit, Partial-Fraction
-- Inverse Sum = N^2, Cauchy Determinant Step & Conditioning (Theorems 17-21)
-- ============================================================================

/-- Closed-form partial-fraction residue vector `v_j = (-1)^(N-j) (N+j-1)! / ((j-1)!^2 (N-j)!)`
    solving `H^(N) * v = 1`. -/
def hilbertResidueVec (N j : Nat) : Int :=
  let mag := (fact (N + j - 1) / (fact (j - 1) * fact (j - 1) * fact (N - j)) : Nat)
  if (N - j) % 2 = 0 then (mag : Int) else -(mag : Int)

def checkHilbertOneSumFrac (N : Nat) : Bool :=
  let rowOk := (List.range N).all fun i0 =>
    let i := i0 + 1
    let s := (List.range N).foldl
      (fun acc j0 => fadd acc (hilbertResidueVec N (j0 + 1), ((i + j0 : Nat) : Int))) (0, 1)
    feq s (1, 1)
  let totSum := (List.range N).foldl (fun acc j0 => acc + hilbertResidueVec N (j0 + 1)) (0 : Int)
  rowOk && (totSum == ((N * N : Nat) : Int))

/-- Exact Hilbert inverse entry `[(H^(N))^{-1}]_{ij}` via Cauchy-binomial closed form. -/
def hilbertInvEntry (N i j : Nat) : Int :=
  let mag := (i + j - 1) * binom (N + i - 1) (N - j) * binom (N + j - 1) (N - i)
               * binom (i + j - 2) (i - 1) * binom (i + j - 2) (i - 1)
  if (i + j) % 2 = 0 then (mag : Int) else -(mag : Int)

def hilbertFrac (i j : Nat) : Int × Int :=
  (1, ((i + j - 1 : Nat) : Int))

/-- Integer-scaled Hilbert matrix `M^(N)_{ij} = 2520 / (i + j - 1)` for `1 ≤ i, j ≤ 5`
    (since `2520 = lcm(1,...,9)` divides every `i + j - 1 ≤ 9` cleanly, `det M^(N) = 2520^N det H^(N)`). -/
def hilbertScaledInt (i j : Nat) : Int :=
  ((2520 / (i + j - 1) : Nat) : Int)

def checkHilbertInvAndStepFrac (N : Nat) : Bool :=
  let invOk := checkMatInvFrac N hilbertFrac (fun i j => (hilbertInvEntry N i j, 1))
  let diagOk := (List.range N).all fun k0 =>
    let k := k0 + 1
    let dForm : Int :=
      (((2 * k - 1) * binom (N + k - 1) (N - k) * binom (N + k - 1) (N - k)
         * binom (2 * k - 2) (k - 1) * binom (2 * k - 2) (k - 1) : Nat) : Int)
    hilbertInvEntry N k k == dForm
  let detStepOk :=
    if N < 5 then
      let dN := detInt N hilbertScaledInt
      let dNp1 := detInt (N + 1) hilbertScaledInt
      let denomStep : Int := (((2 * N + 1) * binom (2 * N) N * binom (2 * N) N : Nat) : Int)
      (dN > 0) && (dNp1 * denomStep == 2520 * dN)
    else
      detInt 5 hilbertScaledInt * 266716800000 == (2520 : Int) ^ 5
  invOk && diagOk && detStepOk

-- ============================================================================
-- SECTION 6: Quantitative Discrete Opial-Beesack-Lasota Exact SOS Deficit
-- Identities — 1-Endpoint Right/Left/Midpoint AND Sharp Even/Odd 2-Endpoint!
-- (Theorems 22-26)
-- ============================================================================

-- Helpers for Theorem 26 (sharp two-endpoint discrete midpoint Opial for ALL N >= 2!)

/-- Positive rising increment `(y k - y (k-1))_+`. -/
def posInc (y : Nat → Int) (k : Nat) : Int :=
  if y (k - 1) ≤ y k then y k - y (k - 1) else 0

/-- Positive falling decrement `(y (k-1) - y k)_+`. -/
def negInc (y : Nat → Int) (k : Nat) : Int :=
  if y k < y (k - 1) then y (k - 1) - y k else 0

def isRising (y : Nat → Int) (k : Nat) : Int :=
  if y (k - 1) ≤ y k then 1 else 0

def isFalling (y : Nat → Int) (k : Nat) : Int :=
  if y k < y (k - 1) then 1 else 0

end HardyCarlemanHilbertOpial


