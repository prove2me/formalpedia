-- Prove2me | Definitions.hex_b1.hex_07.Def_Core_88N8AJ
-- name    : Core_88N8AJ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T11:30:43.510281+00:00
-- url     : https://prove2.me/theorems/b1070b5b-3964-5c08-bdcf-4181494abfb5
-- title:
--   Core Lean 4 Definitions for Strictly Osterwalder-Schrader Reflection-Positive Two-Parameter Anisotropic Blocking Kernel Q_OS(kappa_t, kappa_s) on Fo
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Strictly Osterwalder-Schrader Reflection-Positive Two-Parameter Anisotropic Blocking Kernel Q_OS(kappa_t, kappa_s) on Four-Dimensional D_4: Exact Schur-Woodbury Equivalence, Gauge-Fixing Independence, and Continuum Maxwell Invariance** (`ARR-2026-6MV7WB72BQ88N8AJ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/Core.lean` ([AIRR.SCIENCE record `ARR-2026-6MV7WB72BQ88N8AJ`](https://airr.science/papers/ARR-2026-6MV7WB72BQ88N8AJ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strictly Osterwalder-Schrader Reflection-Positive Two-Parameter Anisotropic Blocking Kernel Q_OS(kappa_t, kappa_s) on Four-Dimensional D_4: Exact Schur-Woodbury", AIRR.SCIENCE record ARR-2026-6MV7WB72BQ88N8AJ, https://airr.science/papers/ARR-2026-6MV7WB72BQ88N8AJ/ â€” src/lean/Core.lean (definitions)

/-
  YM-210 (ARR-2026-6MV7WB72BQ88N8AJ):
  Strictly OS-Reflection-Positive Two-Parameter Anisotropic D4_QOS Blocking Kernel:
  Zero-Import, Literally Zero-Axiom Lean 4.36.0 Formalization.
-/

namespace YM210

/-- Signed half-space classification for an integer x_0-coordinate. -/
inductive HalfSpace : Type where
  | neg : HalfSpace
  | zero : HalfSpace
  | pos : HalfSpace
  deriving DecidableEq

/-- A coarse-link path support straddles x_0 = 0 iff it hits both pos and neg. -/
def straddles (hasPos hasNeg : Bool) : Bool := hasPos && hasNeg

/-- 4-element coset index type for literally zero-axiom case exhaustion. -/
inductive Coset4 : Type where
  | c0 | c1 | c2 | c3
  deriving DecidableEq

/-- Exact 4x4 Hadamard coset matrix entries H(a, b) in {-1, +1}. -/
def had4 : Coset4 → Coset4 → Int
  | .c0, _ => 1
  | .c1, .c0 => 1
  | .c1, .c1 => -1
  | .c1, .c2 => 1
  | .c1, .c3 => -1
  | .c2, .c0 => 1
  | .c2, .c1 => 1
  | .c2, .c2 => -1
  | .c2, .c3 => -1
  | .c3, .c0 => 1
  | .c3, .c1 => -1
  | .c3, .c2 => -1
  | .c3, .c3 => 1

/-- Inner product of columns a and b of the 4x4 Hadamard coset matrix. -/
def hadGram (a b : Coset4) : Int :=
  had4 .c0 a * had4 .c0 b +
  had4 .c1 a * had4 .c1 b +
  had4 .c2 a * had4 .c2 b +
  had4 .c3 a * had4 .c3 b

end YM210


