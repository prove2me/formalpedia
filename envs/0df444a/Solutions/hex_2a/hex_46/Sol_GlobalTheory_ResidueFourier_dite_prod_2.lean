-- Prove2me | solution 2 for GlobalTheory.ResidueFourier.dite_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:21:57.711921+00:00
-- url     : https://prove2.me/submissions/627c0dd6-5593-46e3-adea-ddd73ad438f6

import Mathlib
set_option autoImplicit false
open Classical
theorem solution {ι : Type} (Q : Finset ι) (p : ι → Prop) (f : ∀ i, p i → ℂ) :
    (if h : ∀ i ∈ Q, p i then ∏ i ∈ Q.attach, f i.1 (h i.1 i.2) else 0) =
      ∏ i ∈ Q.attach, if h : p i.1 then f i.1 h else 0 := by
  split_ifs with h
  · exact Finset.prod_congr rfl (fun i _ => by rw [dif_pos (h i.1 i.2)])
  · push_neg at h
    obtain ⟨i, hi, hp⟩ := h
    symm
    apply Finset.prod_eq_zero (i := ⟨i, hi⟩) (Finset.mem_attach _ _)
    simp [hp]
