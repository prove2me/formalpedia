-- Prove2me | Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG
-- name    : EseCriticalDimensionCore_82B8AG
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T00:44:26.809764+00:00
-- url     : https://prove2.me/theorems/e0cf27cb-4fe7-5394-806d-d1bd91e5cd1a
-- title:
--   Core Lean 4 Definitions for Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains** (`ARR-2026-1JTPGKD16582B8AG`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/EseCriticalDimensionCore.lean` ([AIRR.SCIENCE record `ARR-2026-1JTPGKD16582B8AG`](https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains", AIRR.SCIENCE record ARR-2026-1JTPGKD16582B8AG, https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/ (DOI: 10.5281/zenodo.24731629) — src/lean/EseCriticalDimensionCore.lean (definitions)

/-
  EseCriticalDimensionCore.lean
  Frontier F40 (ARR-2026-1JTPGKD16582B8AG) — Standalone Constructive Lean 4.36.0 Core

  Zero Mathlib dependencies, zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`.
  Compiles cleanly with `lean -DwarningAsError=true`.

  Mechanizes the algebraic, Diophantine, critical-dimension exponent, and cleared-denominator
  rational core of Early State Exclusion (ESE) in symmetric PST Jacobi spin chains:
    1. Exact n=4 and n=5 residue-weight ratios and cleared-denominator identities
       (Theorem 1.1 algebraic core).
    2. Exact n=6 weight-cancellation identity and cleared-denominator rational certificates
       for Case A (`55 < 56`) and Case B (`x^2 >= 9`, `f1(5/2) + g1(pi)` margin, `[pi, 4]` margin)
       (Theorem 1.2 algebraic core).
    3. Sharp critical-dimension exponent phase transitions (`n_even >= 8`, `n_odd >= 11`),
       exact critical boundary weight normalizations (`n = 6, 9`), and `n = 9` boundary-layer
       rational certificates (Leibniz alternating-series radius `54^2 < 30 * 10^2`,
       sum-of-squares bound `1 + M^2 + (M+1)^2 + (M+2)^2 < 3*(M+2)^2`, and macroscopic
       quadratic margin `343 * 12 > 29 * 121`) (Theorem 1.3 algebraic core).
    4. Zero-axiom `rfl` kernel certificates on exact primitive PST spectra (including full
       `gcd = 1` check and BOTH `nu_1 == 1, 3 (mod 4)` branches for even chains) across
       even (`n = 4, 6, 8`) and odd (`n = 5, 9, 11`) dimensions.
-/

namespace AirrF40EseCriticalDimension

/-! ### Part 1: Exact `n = 4` and `n = 5` Algebraic Residue Identities (Theorem 1.1 Core) -/

/-! ### Part 2: Exact `n = 6` Algebraic Cancellation & Monotonicity Certificates (Theorem 1.2 Core) -/

/-! ### Part 3: Sharp Critical-Dimension Phase Transitions & `n = 9` Boundary Layer (Theorem 1.3 Core) -/

/-! ### Part 4: Zero-Axiom `rfl` Kernel Certificates on Primitive PST Spectra (with `gcd = 1`) -/

def listGcd : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

/-- Decidable check that a strictly increasing list of positive integers satisfies the
    primitive ODD-chain PST condition: `mu_j == j (mod 2)` and `gcd(mu_1, ..., mu_m) = 1`. -/
def isValidOddPstSpecAux (idx : Nat) (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (prev < x) && (x % 2 == idx % 2) && isValidOddPstSpecAux (idx + 1) x xs

def isValidOddPstSpec (mus : List Nat) : Bool :=
  !mus.isEmpty && isValidOddPstSpecAux 1 0 mus && (listGcd mus == 1)

/-- Decidable check that a strictly increasing list of positive integers satisfies the
    primitive EVEN-chain PST condition: `nu_1` odd (allowing BOTH `nu_1 == 1` and `nu_1 == 3` mod 4),
    consecutive gaps `nu_{j+1} - nu_j == 2 (mod 4)`, and `gcd(nu_1, ..., nu_m) = 1`. -/
def isValidEvenPstSpecAux (wantMod4 : Nat) (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    let nextMod := if wantMod4 == 1 then 3 else 1
    (prev < x) && (x % 4 == wantMod4) && isValidEvenPstSpecAux nextMod x xs

def isValidEvenPstSpec (nus : List Nat) : Bool :=
  match nus with
  | [] => false
  | x :: _ =>
    let startMod := x % 4
    (startMod == 1 || startMod == 3) &&
    isValidEvenPstSpecAux startMod 0 nus &&
    (listGcd nus == 1)

end AirrF40EseCriticalDimension

/-! ### Exhaustive Axiom Audit (0 `Classical.choice`, 0 `sorryAx`, 0 `Lean.ofReduceBool`) -/


