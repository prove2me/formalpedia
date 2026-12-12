-- Prove2me | Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
-- name    : QuantumMetrologyGeometry_8BRT3Q
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T06:21:09.692403+00:00
-- url     : https://prove2.me/theorems/e9f29171-b338-5590-80ee-85764b778c03
-- title:
--   Core Lean 4 Definitions for Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumMetrologyGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-3PSD38YBAW8BRT3Q`](https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean (definitions)

/-
  Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings,
  and Finite-N Channel-Extension Geometry
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, core axioms only).
-/

namespace QuantumMetrologyGeometry

def intAbs (x : Int) : Int :=
  if 0 ≤ x then x else -x

def sumDot : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + sumDot rest

def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: rest => a * a + sumSqFst rest

def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: rest => b * b + sumSqSnd rest

def sumCrossSq (a b : Int) : List (Int × Int) → Int
  | [] => 0
  | (c, d) :: rest => (a * d - b * c) * (a * d - b * c) + sumCrossSq a b rest

/-! ### Theorem 1: Inductive Cauchy–Schwarz Inequality over Lists -/

/-! ### Theorems 2–6: Theorem 2.1 (Spectral Incompatibility Ceiling & Odd-Parameter Holevo–SLD Parity) -/

def sumWeightedDiff : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * (pj - pk) + sumWeightedDiff rest

def sumWeightedSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * (pj + pk) + sumWeightedSum rest

def allSpectralValid (pmin pmax : Int) : List (Int × Int × Int) → Prop
  | [] => True
  | (w, pj, pk) :: rest =>
      0 ≤ w ∧ pmin ≤ pj ∧ pj ≤ pmax ∧ pmin ≤ pk ∧ pk ≤ pmax ∧ allSpectralValid pmin pmax rest

/-! ### Theorems 7–10: Theorem 3.1 (Gill–Massar vs. Holevo Separation & Tomography Dichotomy) -/

def sumFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: rest => a + sumFst rest

def sumSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: rest => b + sumSnd rest

def allPairsProdGe (c : Int) : List (Int × Int) → Prop
  | [] => True
  | (a, b) :: rest => 0 ≤ a ∧ 0 ≤ b ∧ c * c ≤ a * b ∧ allPairsProdGe c rest

/-! ### Theorems 11–17: Theorem 4.1 (Exact Non-Asymptotic Finite-N Fujiwara–Imai Laws) -/

/-! ### Theorems 18–23: Theorem 5.1 (All-s, All-(k, l) Ancilla-Assisted Depolarizing Law & Bell Suboptimality) -/

/-! ### Theorems 24–26: Theorem 6.1 (Spectral-Asymmetry QFI–Wigner–Yanase–Variance Envelope & Speed Limit) -/

def sumWeightedSqDiff : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * ((pj - pk) * (pj - pk)) + sumWeightedSqDiff rest

def sumWeightedSqSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * ((pj + pk) * (pj + pk)) + sumWeightedSqSum rest

end QuantumMetrologyGeometry


