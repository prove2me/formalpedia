-- Prove2me | Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX
-- name    : DistanceKemenyConstantCore_8HWTCX
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T03:07:44.306133+00:00
-- url     : https://prove2.me/theorems/1f358858-8eeb-5d2b-87aa-980e20f1fabb
-- title:
--   Core Lean 4 Definitions for Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs** (`ARR-2026-4G3B4T37278HWTCX`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/DistanceKemenyConstantCore.lean` ([AIRR.SCIENCE record `ARR-2026-4G3B4T37278HWTCX`](https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean (definitions)

/-
DistanceKemenyConstantCore.lean
Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F50:
  "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks
   on Finite Metric Spaces and Graphs"

Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
compiles cleanly under `lean -DwarningAsError=true`.
-/

namespace DistanceKemeny

/-! ### 1. Exact Kemeny Excess, Equilateral Lower Bound & Stability (Theorem 1.1) -/

/-! ### 2. Theorem 1.2(a): Self-Contained Spectral Gap `partial_2(W) >= n * w_min / t_max` -/

def sumT (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (t, _) :: rest => t + sumT rest

def sumTY (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (t, y) :: rest => t * y + sumTY rest

def sumTY2 (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (t, y) :: rest => t * (y * y) + sumTY2 rest

def sumTShift2 (c : Int) (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (t, y) :: rest => t * ((y - c) * (y - c)) + sumTShift2 c rest

def sumShift2 (c : Int) (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (_, y) :: rest => (y - c) * (y - c) + sumShift2 c rest

/-! ### 3. Theorem 1.2(b): Universal Metric Cheeger Conductance & Constant-Window Collapse -/

/-! ### 4. Theorem 1.3 & 1.4: Exact Closed-Form `K_{m,m}` Identity & Rational Constant Certificate -/

/-! ### Exhaustive Axiom Audit -/

end DistanceKemeny


