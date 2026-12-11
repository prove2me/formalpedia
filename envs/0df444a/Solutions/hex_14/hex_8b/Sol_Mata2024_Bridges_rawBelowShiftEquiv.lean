-- Prove2me | solution 1 for Mata2024.Bridges.rawBelowShiftEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:47:24.652762+00:00
-- url     : https://prove2.me/submissions/2bc4ea2d-9f41-4a73-bccf-959d1241665f

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (X : ℝ≥0→Ω→ℝ) (ω : Ω) (x a : ℝ) :
    strictBelow (fun t w => x + X t w) a ω = strictBelow X (a-x) ω ∧
    weakBelow (fun t w => x + X t w) a ω = weakBelow X (a-x) ω := by
  constructor
  · unfold strictBelow
    congr 1
    ext t
    simp only [mem_setOf_eq]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, by linarith, rfl⟩
  · unfold weakBelow
    congr 1
    ext t
    simp only [mem_setOf_eq]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, by linarith, rfl⟩
