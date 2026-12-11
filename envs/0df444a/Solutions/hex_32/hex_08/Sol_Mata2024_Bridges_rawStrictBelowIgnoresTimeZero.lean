-- Prove2me | solution 1 for Mata2024.Bridges.rawStrictBelowIgnoresTimeZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:47:38.822144+00:00
-- url     : https://prove2.me/submissions/32bbdd2a-775f-4971-ae07-8ebc5e961636

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (X : ℝ≥0→Ω→ℝ) (ω : Ω)
    (x a : ℝ) (hx : a ≤ x+X 0 ω) :
    strictBelow (fun t w => x+X t w) a ω = firstBelow (fun t w => x+X t w) a ω := by
  unfold strictBelow firstBelow
  congr 1
  ext t
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, ?_, hs, rfl⟩
    rcases eq_or_ne s 0 with rfl | h
    · linarith
    · exact pos_iff_ne_zero.mpr h
  · rintro ⟨s, _, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
