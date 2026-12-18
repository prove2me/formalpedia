-- Prove2me | solution 1 for IdentifyControl.example_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:17:48.87973+00:00
-- url     : https://prove2.me/submissions/ce424e65-499d-4b3f-860a-1b28be964146

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

open IdentifyControl

theorem solution :
    let X : Set (Fin 3 → ℝ) := {![0, 0, 0], ![0, 1, 1], ![1, 0, 2], ![1, 1, 3]}
    X = {x | (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) ∧ x 2 = 2 * x 0 + x 1} ∧
      IsIdentifying X {2} ∧ ¬ IsControlling X linearCosts {2} := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp <;> norm_num
    · rintro ⟨h0 | h0, h1 | h1, h2⟩
      · left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; left; funext i; fin_cases i <;> simp [h0, h1, h2] <;> norm_num
      · right; right; right; funext i; fin_cases i <;> simp [h0, h1, h2] <;> norm_num
  · intro x hx x' hx' hne
    refine ⟨2, Finset.mem_singleton_self _, ?_⟩
    intro h2
    apply hne
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;>
      simp_all <;> norm_num at h2
  · intro hS
    obtain ⟨γ, hγ⟩ := hS (fun x => x 1) ⟨![0, 1, 0], fun x => by simp [Fin.sum_univ_three]⟩
      ![0, 1, 1] (by simp [X])
    have h0 := hγ ![0, 0, 0] (by simp [X])
    have h2 := hγ ![1, 0, 2] (by simp [X])
    simp at h0 h2
    linarith
