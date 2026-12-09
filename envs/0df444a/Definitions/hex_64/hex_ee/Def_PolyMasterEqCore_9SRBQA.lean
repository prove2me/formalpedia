-- Prove2me | Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA
-- name    : PolyMasterEqCore_9SRBQA
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T03:00:24.183877+00:00
-- url     : https://prove2.me/theorems/64ee2596-824f-57b4-a966-cf499b5d2fac
-- title:
--   Core Lean 4 Definitions for Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems** (`ARR-2026-52KPQAG60R9SRBQA`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/PolyMasterEqCore.lean` ([AIRR.SCIENCE record `ARR-2026-52KPQAG60R9SRBQA`](https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems", AIRR.SCIENCE record ARR-2026-52KPQAG60R9SRBQA, https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/ (DOI: 10.5281/zenodo.24645675) â€” lean/PolyMasterEqCore.lean (definitions)

/-
  ARR-2026-52KPQAG60R9SRBQA v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Shift-Polynomial Algebra & Cauchy-Convolution Composition Homomorphism
  (P*Q)(S)E = P(S)(Q(S)E), Critical Double-Root Secular Mode Annihilation (S-r)^2 (n*r^n) = 0,
  Characteristic-Root Exponential Annihilation, and Arbitrary-n Trace-Preserving
  Discrete Matrix-Generator Conservation sum_i (G^k rho)_i = sum_j rho_j.
-/

namespace PolyMasterEqCore

/-! ## Section 1: Shift-Polynomial Operator Algebra & Cauchy-Convolution Homomorphism -/

def applyPoly : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: ps, E, t => c * E t + applyPoly ps E (t + 1)

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | c :: ps, q => polyAdd (polyScale c q) (0 :: polyMul ps q)

/-! ## Section 2: Characteristic Exponential Modes & Critical Double-Root Secular Modes -/

def ipow (r : Int) : Nat → Int
  | 0 => 1
  | n + 1 => r * ipow r n

def evalPoly (p : List Int) (r : Int) : Int :=
  applyPoly p (ipow r) 0

/-! ## Section 3: Arbitrary-n Trace-Preserving Discrete Matrix-Generator Conservation -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def matStep {n : Nat} (G : Fin n → Fin n → Int) (rho : Fin n → Int) : Fin n → Int :=
  fun i => sumFin (fun j => G i j * rho j)

def matIter {n : Nat} (G : Fin n → Fin n → Int) : Nat → (Fin n → Int) → (Fin n → Int)
  | 0, rho => rho
  | k + 1, rho => matStep G (matIter G k rho)

end PolyMasterEqCore


