-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45SimpleAtomUnitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:33:23.552823+00:00
-- url     : https://prove2.me/submissions/9ad0b264-e04e-47dd-9bbd-dcd2dba00261

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- Integer-valued singleton masses in simple time fibres are zero or one. -/
theorem solution (μ : Measure (ℝ × ℝ))
    (hNat : ∀ p : ℝ × ℝ, ∃ n : ℕ, μ {p} = n)
    (hSimple : ∀ t : ℝ, μ ({t} ×ˢ (univ : Set ℝ)) ≤ 1) :
    ∀ p : ℝ × ℝ, μ {p} = 0 ∨ μ {p} = 1 := by
  intro p
  obtain ⟨n,hn⟩ := hNat p
  have hle := (measure_mono (show {p} ⊆ {p.1} ×ˢ (univ : Set ℝ) by simp)).trans
    (hSimple p.1)
  rw [hn] at hle
  have hn1 : n ≤ 1 := by exact_mod_cast hle
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with h | h <;> simp [hn,h]
