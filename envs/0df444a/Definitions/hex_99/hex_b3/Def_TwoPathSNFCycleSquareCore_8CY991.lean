-- Prove2me | Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991
-- name    : TwoPathSNFCycleSquareCore_8CY991
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T18:28:32.774482+00:00
-- url     : https://prove2.me/theorems/99b38a2f-6918-51c1-a986-ec7479779293
-- title:
--   Core Lean 4 Definitions for Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matri
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matrices of 2-Paths P_n^2 and Cycle Squares C_n^2** (`ARR-2026-5Q81NFMHXH8CY991`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TwoPathSNFCycleSquareCore.lean` ([AIRR.SCIENCE record `ARR-2026-5Q81NFMHXH8CY991`](https://airr.science/papers/ARR-2026-5Q81NFMHXH8CY991/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matrices of 2-Paths P_n^2 and Cycle Squares C", AIRR.SCIENCE record ARR-2026-5Q81NFMHXH8CY991, https://airr.science/papers/ARR-2026-5Q81NFMHXH8CY991/ â€” src/lean/TwoPathSNFCycleSquareCore.lean (definitions)

/-!
# TwoPathSNFCycleSquareCore.lean

Strictly constructive, Mathlib-free Lean 4.36.0 formalization of the exact algebraic
identities underlying Frontier F74 (`ARR-2026-5Q81NFMHXH8CY991`):
1. Exact 2-step unimodular reduction of the `(n-2) x (n-2)` submatrix
   `D(P_n^2)[2..n-1, 0..n-3]` for ALL `n ≥ 4` (certifying `det = -1` and hence
   `d_1 = ... = d_{n-2} = 1` in the Smith Normal Form of `D(P_n^2)`).
2. Universal coprimality `gcd(2*m + 1, m*(m + 1)) = 1` and exact denominator /
   integrality identities for the Graham-Lovász-type closed-form inverse `D(P_n^2)^{-1}`.
3. Universal lag-2 circulant second-difference identities `Δ_2(r) = d(r+2) - 2d(r) + d(r-2)`
   for cycle squares `C_n^2` across all four residue classes `n mod 4`.
4. Exact mod-12 counting identity for `C_{4q+1}^2` positive/zero eigenvalues and
   kernel-decided exact finite checks of `D(P_n^2) * M_n = sigma_n * I_n` (`n = 4..8`) and
   `C_n^2` antipodal lag-2 differences (`n = 8..11`).

Every theorem below uses ZERO `Classical.choice`, ZERO `sorryAx`, and ZERO
`Lean.ofReduceBool` (verified via `#print axioms` under `-DwarningAsError=true`).
-/

namespace TwoPathSNFCycleSquare

/-- Constructive `Int` equality avoiding `BEq Int` (`Classical.choice`-free). -/
def eqInt (a b : Int) : Bool := decide (a = b)

/-- 2-path distance `g_2(d) = ceil(d / 2) = (d + 1) / 2`. -/
def g2 (d : Nat) : Nat := (d + 1) / 2

/-- Entry `(i, j)` of `D(P_n^2)`. -/
def dP2 (i j : Nat) : Int :=
  let d := if i ≥ j then i - j else j - i
  (g2 d : Int)

/-! ## Section 1: Universal 2-Step Unimodular Reduction of `D(P_n^2)[2..n-1, 0..n-3]` -/

/-- Entry `(i, j)` of the `(n-2) x (n-2)` submatrix `M_sub` (`0 ≤ i, j ≤ n - 3`)
after Step 1 (`R_i ← R_i - R_{i-2}` for `i ≥ 2`) and Step 2 (`C_j ← C_j - C_{j-1}` for `j ≥ 1`). -/
def redEntry (i j : Nat) : Int :=
  let step1 (r c : Nat) : Int :=
    if r ≥ 2 then dP2 (r + 2) c - dP2 r c else dP2 (r + 2) c
  if j ≥ 1 then step1 i j - step1 i (j - 1) else step1 i 0

/-! ## Section 2: Exact Coprimality & Inverse Denominator Identities for `SNF(D(P_n^2))` -/

/-! ## Section 3: Universal Lag-2 Circulant Second-Difference Law for Cycle Squares `C_n^2` -/

/-- Exact cycle-square distance `d_{C_n^2}(0, r)` for `0 ≤ r < n`. -/
def dC2 (n r : Nat) : Int :=
  let r' := r % n
  let dist := if r' ≤ n - r' then r' else n - r'
  (g2 dist : Int)

/-- Lag-2 circulant second difference `Δ_2(n, r) = d(r+2) - 2*d(r) + d(r-2)` (indices mod `n`). -/
def delta2C (n r : Nat) : Int :=
  dC2 n ((r + 2) % n) - 2 * dC2 n (r % n) + dC2 n ((r + n - 2) % n)

/-! ## Section 4: Exact Mod-12 Inertia Counting & Kernel-Decided Finite Certificates -/

def altS (i : Nat) : Int := if i % 2 = 0 then 1 else -1

def lapP (n i j : Nat) : Int :=
  if i == j then
    if n <= 1 then 0
    else if i == 0 || i == n - 1 then 1 else 2
  else if i + 1 == j || j + 1 == i then -1
  else 0

def uVec (n k : Nat) : Int :=
  (if k == 0 then 1 else 0) + (if k == n - 1 then 1 else 0)

def wVec (n k : Nat) : Int :=
  2 * altS k - (if k == 0 then 1 else 0) + (if k == n - 1 then 1 else 0)

def vVec (n k : Nat) : Int :=
  2 * (n : Int) * altS k - ((n : Int) + 1) * uVec n k

def invScaledEntry (n i j : Nat) : Int :=
  let ni : Int := (n : Int)
  if n % 2 == 0 then
    (0 - ni) * lapP n i j + uVec n i * uVec n j + wVec n i * wVec n j
  else
    (0 - ni * (ni * ni - 1)) * lapP n i j + (ni * ni - 1) * (uVec n i * uVec n j) + vVec n i * vVec n j

def checkInv (n : Nat) : Bool :=
  let ni : Int := (n : Int)
  let scale : Int := if n % 2 == 0 then ni else ni * (ni * ni - 1)
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      let acc := (List.range n).foldl (fun s k => s + dP2 i k * invScaledEntry n k j) 0
      eqInt acc (if i == j then scale else 0)

/-! ## Exhaustive Constructive Axiom Audit -/

end TwoPathSNFCycleSquare


