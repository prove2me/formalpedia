-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:36:33.456476+00:00
-- url     : https://prove2.me/submissions/6045debf-9e5f-41c5-8c42-359985783302

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} =
      {b : NNReal × E | b.1 = 0} := by
  apply Set.Subset.antisymm
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := hb
    simp only [Set.mem_ofPred_eq] at ha
    simp only [Set.mem_ofPred_eq]
    exact tsub_eq_zero_of_le ha
  · intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    refine ⟨(s, b.2), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      exact le_rfl
    · simp only
      have h : s - s = (0 : NNReal) := by simp
      simp only [h]
      apply Prod.ext
      · simp [hb]
      · rfl
