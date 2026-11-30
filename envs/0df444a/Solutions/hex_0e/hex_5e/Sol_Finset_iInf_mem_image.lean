-- Prove2me | solution 1 for Finset.iInf_mem_image
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:53:31.654842+00:00
-- url     : https://prove2.me/submissions/2a25476d-08b0-4c2d-9ff0-89ab9b9d8df5

import Mathlib

variable {α ι : Type*} [CompleteLinearOrder α]

set_option autoImplicit false

theorem solution (f : ι → α) {s : Finset ι} (h : s.Nonempty) :
    ⨅ i ∈ s, f i ∈ s.image f := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s f h
  refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
  refine le_antisymm ?_ ?_
  · refine le_iInf (fun j => ?_)
    by_cases hj : j ∈ s
    · exact le_iInf (fun _ => hmin j hj)
    · simp [hj]
  · exact (iInf_le (fun i => ⨅ (_ : i ∈ s), f i) i).trans
      (iInf_le (fun _ : i ∈ s => f i) hi)
