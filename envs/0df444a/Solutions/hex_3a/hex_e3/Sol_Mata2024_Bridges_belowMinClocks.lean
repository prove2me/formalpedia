-- Prove2me | solution 1 for Mata2024.Bridges.belowMinClocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:37:17.427093+00:00
-- url     : https://prove2.me/submissions/f8544ce7-f397-49a0-b3ca-fd5de2597329

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (Y Z : ℝ≥0→Ω→ℝ) (a : ℝ) (ω : Ω) :
    let K (t : ℝ≥0) (w : Ω) := min (Y t w) (Z t w)
    strictBelow K a ω = min (strictBelow Y a ω) (strictBelow Z a ω) ∧
      weakBelow K a ω = min (weakBelow Y a ω) (weakBelow Z a ω) := by
  dsimp only
  constructor
  · unfold strictBelow
    rw [← sInf_union]
    congr 1
    ext s
    simp only [mem_setOf_eq,min_lt_iff,mem_union]
    constructor
    · rintro ⟨t,h|h,rfl⟩
      · exact Or.inl ⟨t,h,rfl⟩
      · exact Or.inr ⟨t,h,rfl⟩
    · rintro (⟨t,h,rfl⟩|⟨t,h,rfl⟩)
      · exact ⟨t,Or.inl h,rfl⟩
      · exact ⟨t,Or.inr h,rfl⟩
  · unfold weakBelow
    rw [← sInf_union]
    congr 1
    ext s
    simp only [mem_setOf_eq,min_le_iff,mem_union]
    constructor
    · rintro ⟨t,h|h,rfl⟩
      · exact Or.inl ⟨t,h,rfl⟩
      · exact Or.inr ⟨t,h,rfl⟩
    · rintro (⟨t,h,rfl⟩|⟨t,h,rfl⟩)
      · exact ⟨t,Or.inl h,rfl⟩
      · exact ⟨t,Or.inr h,rfl⟩
