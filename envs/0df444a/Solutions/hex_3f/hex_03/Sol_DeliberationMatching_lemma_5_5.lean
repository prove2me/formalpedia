-- Prove2me | solution 1 for DeliberationMatching.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:50:08.008941+00:00
-- url     : https://prove2.me/submissions/af4f0206-f455-42f0-90b1-09a640ac3a81

import Mathlib
import Definitions.hex_9c.hex_e7.Def_DeliberationMatching_Submodular

set_option autoImplicit false

open DeliberationMatching

theorem solution (A B C : ℝ) :
    IsSubmodular (fun x y => max (max (A + x) (B + y)) (C + x + y)) := by
  intro x₁ x₂ y₁ y₂ hx hy
  have bounds (x y : ℝ) :=
    max_le_iff.mp (le_refl (max (max (A + x) (B + y)) (C + x + y)))
  obtain ⟨hab, hc⟩ := bounds x₁ y₂
  obtain ⟨ha, hb⟩ := max_le_iff.mp hab
  obtain ⟨hab', hc'⟩ := bounds x₂ y₁
  obtain ⟨ha', hb'⟩ := max_le_iff.mp hab'
  generalize max (max (A + x₁) (B + y₂)) (C + x₁ + y₂) = s at *
  generalize max (max (A + x₂) (B + y₁)) (C + x₂ + y₁) = t at *
  simp only [max_def]
  split_ifs <;> linarith
