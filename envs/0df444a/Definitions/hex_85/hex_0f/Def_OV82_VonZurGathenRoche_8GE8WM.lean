-- Prove2me | Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
-- name    : OV82_VonZurGathenRoche_8GE8WM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T05:35:42.326264+00:00
-- url     : https://prove2.me/theorems/850f7790-4ed6-505d-a72c-2d81723317eb
-- title:
--   Core Lean 4 Definitions for Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Cl
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OV82_VonZurGathenRoche.lean` ([AIRR.SCIENCE record `ARR-2026-6KF6QNTQSA8GE8WM`](https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean (definitions)

/-!
# OV-82 Standalone Lean 4.36.0 Verification Kernel (v2)
Paper: "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity,
Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2
Binomial Congruences for the von zur Gathen--Roche Conjecture"
ARR ID: ARR-2026-6KF6QNTQSA8GE8WM (v2)

Zero external imports, zero `sorry`, zero custom axioms.
Every public theorem below is verified by the Lean 4.36.0 kernel under
`-DwarningAsError=true`, and its exact axiom footprint is recorded verbatim in
`data/lean_axioms_audit.txt`.
-/

namespace OV82

/-! ## Section 1: Binomial Core -/

/-- Standard binomial coefficient `C(n, k)` on `Nat`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Finite sum `f 0 + f 1 + ... + f m` over `Nat`. -/
def sumRangeNat (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | m + 1 => sumRangeNat f m + f (m + 1)

/-- Finite sum `f 0 + f 1 + ... + f m` over `Int`. -/
def sumRange (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | m + 1 => sumRange f m + f (m + 1)

/-! ## Section 2: Universal Centered-Moment Parity Decoupling and Restriction Inheritance -/

/-- Alternating sign `(-1)^k` in `Int`. -/
def altSign (k : Nat) : Int :=
  if k % 2 == 0 then 1 else -1

/-- Centered-moment kernel `K_{n,r}(k) = (-1)^k * C(n, k) * (2k - n)^r`. -/
def momentKernel (n r k : Nat) : Int :=
  altSign k * (binom n k : Int) * ((2 * (k : Int) - (n : Int)) ^ r)

/-- Centered moment `M_r(g) = ∑_{k=0}^n (-1)^k * C(n, k) * (2k - n)^r * g(k)`. -/
def centeredMoment (n r : Nat) (g : Nat → Int) : Int :=
  sumRange (fun k => momentKernel n r k * g k) n

/-- Alternating binomial moment `∑_{k=0}^n (-1)^k * C(n, k) * p(k)` over `Int`. -/
def polyMoment (n : Nat) (p : Int → Int) : Int :=
  sumRange (fun k => altSign k * (binom n k : Int) * p (k : Int)) n

/-- Elementary-symmetric Möbius coefficient `c_j(g) = ∑_{k=0}^j (-1)^{j-k} * C(j, k) * g(k)`. -/
def mobiusCoeff (j : Nat) (g : Nat → Int) : Int :=
  altSign j * sumRange (fun k => altSign k * (binom j k : Int) * g k) j

/-- Discrete polynomial degree predicate via iterated backward differences. -/
def HasDegAtMost : Nat → (Int → Int) → Prop
  | 0, p => ∃ c : Int, ∀ x, p x = c
  | d + 1, p => HasDegAtMost d (fun x => p x - p (x + 1))

/-! ## Section 3: Vandermonde Minimal-Support Rigidity and Adjacent/Unimodal Classifications -/

/-- 2x2 Vandermonde determinant `k₁ - k₀`. -/
def vander2Det (k₀ k₁ : Int) : Int := k₁ - k₀

/-- 3x3 Vandermonde determinant `(k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁)`. -/
def vander3Det (k₀ k₁ k₂ : Int) : Int := (k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁)

/-! ## Section 4: Composite-(n+1) Construction, Ballot-Difference Reduction, and Mod-p/Mod-2 Congruences -/

/-- Reduced ballot-difference sum for palindromic `g` on odd `n = 2m + 1`:
`B_m(g) = g(0) + ∑_{k=1}^m (-1)^k * (C(2m, k) - C(2m, k - 1)) * g(k)`. -/
def ballotSum (m : Nat) (g : Nat → Int) : Int :=
  g 0 + sumRange (fun k =>
    if k == 0 then 0
    else altSign k * ((binom (2 * m) k : Int) - (binom (2 * m) (k - 1) : Int)) * g k) m

/-- Standard primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! ## Section 5: Kernel-Reduced Finite Witnesses -/

/-- Fast O(n^2) Pascal-row generator using pure `Nat.add` (zero `Nat.div`). -/
def nextPascalRow : List Nat → List Nat
  | [] => [1]
  | a :: rest =>
    let rec go : Nat → List Nat → List Nat
      | prev, [] => [prev]
      | prev, b :: bs => (prev + b) :: go b bs
    a :: go a rest

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => nextPascalRow (pascalRow n)

/-- Check that alternating moment `r` vanishes on support `S` given precomputed `row = pascalRow n`. -/
def checkRowMoment (row : List Nat) (r : Nat) (S : List Nat) : Bool :=
  let evenSum := S.foldl (fun acc k => if k % 2 == 0 then acc + (row[k]?.getD 0) * k ^ r else acc) 0
  let oddSum  := S.foldl (fun acc k => if k % 2 == 1 then acc + (row[k]?.getD 0) * k ^ r else acc) 0
  evenSum == oddSum

/-! ## Complete Axiom Audit of All 39 Public Theorems -/

end OV82


