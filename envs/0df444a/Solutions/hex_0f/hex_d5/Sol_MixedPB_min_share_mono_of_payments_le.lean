-- Prove2me | solution 1 for MixedPB.min_share_mono_of_payments_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:06:10.388109+00:00
-- url     : https://prove2.me/submissions/f1e16da6-e85c-4a2f-971c-2f7586c2e757

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π π' b b' : Fin n → ℝ)
    (hπ : ∀ i, π i ≤ π' i) (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α π' b')
    (hB : 0 < I.budget) (αM αM' : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αM) (h' : IsMinimumVoterBudgetShare I π' b' αM') :
    αM ≤ αM' := by
  obtain ⟨L, ⟨hL, i0, -⟩, rfl⟩ := h
  obtain ⟨L', ⟨-, i1, hi1⟩, rfl⟩ := h'
  obtain ⟨-, L2, ⟨hL2, -⟩, hopt⟩ := hb'
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => π' i + b i)
    ⟨i0, Finset.mem_univ _⟩
  have hmin : IsMinimumEndowment π' b (π' j + b j) :=
    ⟨fun i => hj i (Finset.mem_univ _), j, rfl⟩
  have h1 : π' j + b j ≤ L2 := hopt b _ hb.1 hmin
  have h2 : L2 ≤ L' := hi1 ▸ hL2 i1
  have h3 : L ≤ π' j + b j := (hL j).trans (by linarith [hπ j])
  have hLL : L ≤ L' := by linarith
  apply div_le_div_of_nonneg_right _ hB.le
  exact mul_le_mul_of_nonneg_right hLL (Nat.cast_nonneg n)
