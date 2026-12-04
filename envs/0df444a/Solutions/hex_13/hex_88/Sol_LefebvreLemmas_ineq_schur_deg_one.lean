-- Prove2me | solution 1 for LefebvreLemmas.ineq_schur_deg_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:38:56.859459+00:00
-- url     : https://prove2.me/submissions/50922740-6c28-4b2d-9a84-0225797a218c

import Mathlib
set_option autoImplicit false
theorem solution (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  rcases le_total b a with hba | hab
  · rcases le_total c b with hcb | hbc
    · have hstep0 : c ≤ b := by linarith
      have hstep1 : b ≤ a := by linarith
      rw [← sub_nonneg]
      obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
      obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
      ring_nf
      positivity
    · rcases le_total c a with hca | hac
      · have hstep0 : b ≤ c := by linarith
        have hstep1 : c ≤ a := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
      · have hstep0 : b ≤ a := by linarith
        have hstep1 : a ≤ c := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
  · rcases le_total c a with hca | hac
    · have hstep0 : c ≤ a := by linarith
      have hstep1 : a ≤ b := by linarith
      rw [← sub_nonneg]
      obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
      obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
      ring_nf
      positivity
    · rcases le_total c b with hcb | hbc
      · have hstep0 : a ≤ c := by linarith
        have hstep1 : c ≤ b := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
      · have hstep0 : a ≤ b := by linarith
        have hstep1 : b ≤ c := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
