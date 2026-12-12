-- Prove2me | Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
-- name    : WoodallGCDChainClosure_87PTWT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T01:43:29.841369+00:00
-- url     : https://prove2.me/theorems/793548af-bee7-59b2-8f65-343c4728a731
-- title:
--   Core Lean 4 Definitions for The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/WoodallGCDChainClosure.lean` ([AIRR.SCIENCE record `ARR-2026-0CFZ83B3E087PTWT`](https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean (definitions)

/-
  WoodallGCDChainClosure.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, zero Classical.choice, zero grind)
  for Cycle #5:
    "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness,
     and Complete {0,1}^{3V} Binary Tropical Farkas Closure for Woodall's Conjecture"
-/

namespace WoodallGCD

-- ============================================================================
-- SECTION 1: UNIVERSAL ARITHMETIC & PARITY OF THE GCD INTEGRAL CHAIN FLOOR
-- ============================================================================

/-- Exact numerator `N(τ, ρ) = (τ - 3)*(ρ - 1) + gcd(τ, ρ) - 1`. -/
def gcdNum (τ ρ : Nat) : Nat :=
  (τ - 3) * (ρ - 1) + (Nat.gcd τ ρ - 1)

/-- Exact universal GCD integral chain lower bound `Φ^ℤ_chain(τ, ρ)` over `Int`. -/
def phiZChain (τ ρ : Nat) : Int :=
  1 - ((gcdNum τ ρ / 2 : Nat) : Int) - (((ρ - 1) / τ : Nat) : Int)

/-- Exact Cycle #1 fractional LP lower bound scaled by `2*τ`: `2τ - (τ-1)(τ-2)ρ`. -/
def phiLP2Tau (τ ρ : Nat) : Int :=
  (2 * τ : Int) - (((τ - 1) * (τ - 2) * ρ : Nat) : Int)

-- ============================================================================
-- SECTION 2: THE 4-LINE PREDECESSOR-PAIRING BOOK PROOF (FULL GENERALITY!)
-- ============================================================================

/-- Auxiliary sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumFin (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumFin k f + f k

def negPart (x : Int) : Int := if x < 0 then x else 0
def posPart (x : Int) : Int := if x < 0 then 0 else x

-- ============================================================================
-- SECTION 3: 1-CUT CYCLIC DISCREPANCY IDENTITY & EXACT CHAIN PHASE BOUNDARY
-- ============================================================================

def wChain (i j : Nat) : Int := if i > j then 1 else 0
def muStep (s i : Nat) : Int := if i > s then 1 else 0

-- ============================================================================
-- SECTION 4: CONSTRUCTIVE CONSTANT-CYCLE STURMIAN SHARPNESS (ALL τ ≥ 3, ρ ≥ 1!)
-- ============================================================================

def sturmD (τ ρ i : Nat) : Nat :=
  let q := (ρ - 1) / τ
  let r := ρ - q * τ
  q + ((i + 1) * r) / τ - (i * r) / τ

def sturmM0 (τ ρ : Nat) : Nat :=
  ρ - (ρ - 1) / τ

def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

-- ============================================================================
-- SECTION 5: COMPLETE {0,1}^{3V} BINARY CLOSURE & (4,6) HYPERCUBE SEPARATION
-- ============================================================================

/-- Theorem 35: Exact Sturmian `F_{d*}` sharpness verified directly on the 6 key boundary cells
    `(4,3), (5,2), (5,3), (6,2), (6,3), (7,2)`. -/
def minFSturm (τ ρ : Nat) : Int :=
  sumFin (τ - 2) (fun idx =>
    let j := idx + 1
    (j : Int) * (sturmD τ ρ (((τ - 1) + τ - 1 - (j % τ)) % τ) : Int))

/-- Leading-ones prefix length `L(y)` for a binary vector `y : Nat → Nat` on coordinates `0..n-1`. -/
def leadOnes : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, y =>
    let p := leadOnes k y
    if p = k ∧ y k = 1 then k + 1 else p

end WoodallGCD


