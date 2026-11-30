-- Prove2me | Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
-- name    : Isoperimetric_PrekopaLeindler
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T18:14:50.706609+00:00
-- url     : https://prove2.me/theorems/a01d5c1e-a5ea-43c3-90a1-a3dd82f7ed82
-- title:
--   Prekopa Leindler
-- statement:
--   Definitions and structural lemmas for Prekopa Leindler, from Jonathan Ho (hojonathanho/isoperimetric; see pinned Apache-2.0 LICENSE and source headers)'s pinned Euclidean Isoperimetric Inequality via Prékopa-Leindler and Brunn-Minkowski development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
def append {d : ℕ} (x : Fin d → ℝ) (t : Fin 1 → ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦ if h : i.val < d then x ⟨i.val, h⟩ else t default
def fix {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) : (Fin 1 → ℝ) → ENNReal :=
  F ∘ (append x)
def PLConditions (n : ℕ) (θ : ℝ) (f g h : (Fin n → ℝ) → ENNReal) : Prop :=
  0 < θ ∧ θ < 1 ∧
  Measurable f ∧ Measurable g ∧ Measurable h ∧
  (∀ x y, (f x)^(1-θ) * (g y)^θ ≤ h (x + y))


