-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Geo.SncCoords.exists_perm_first
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:37:48.478003+00:00
-- url     : https://prove2.me/submissions/00b5dfee-b6d0-4268-b8f0-550bddfdfae7

import Mathlib
set_option autoImplicit false
theorem solution {D : ℕ} (E : Finset (Fin D)) :
    ∃ σ : Fin D ≃ Fin D, ∀ i : Fin D, (i : ℕ) < E.card ↔ σ i ∈ E := by
  classical
  have hc : E.card ≤ D := by simpa using Finset.card_le_univ E
  let A : Finset (Fin D) := Finset.univ.filter (fun i => (i : ℕ) < E.card)
  have hA : A.card = E.card := by
    have : A = (Finset.range E.card).attachFin (fun m hm => lt_of_lt_of_le (Finset.mem_range.1 hm) hc) := by
      ext i; simp [A, Finset.mem_attachFin]
    rw [this, Finset.card_attachFin, Finset.card_range]
  have hA' : Aᶜ.card = Eᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hA]
  let e1 : {x // x ∈ A} ≃ {x // x ∈ E} := Finset.equivOfCardEq hA
  let e2 : {x // x ∉ A} ≃ {x // x ∉ E} :=
    (Equiv.subtypeEquivRight (fun x => by simp)).symm.trans
      ((Finset.equivOfCardEq hA').trans (Equiv.subtypeEquivRight (fun x => by simp)))
  let σ : Fin D ≃ Fin D :=
    (Equiv.sumCompl (fun x => x ∈ A)).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun x => x ∈ E)))
  refine ⟨σ, fun i => ?_⟩
  have key : ∀ i, (i ∈ A ↔ σ i ∈ E) := by
    intro i
    by_cases h : i ∈ A
    · have : σ i = (e1 ⟨i, h⟩ : Fin D) := by simp [σ, Equiv.sumCompl_symm_apply_of_pos h]
      simp [this, h]
    · have : σ i = (e2 ⟨i, h⟩ : Fin D) := by simp [σ, Equiv.sumCompl_symm_apply_of_neg h]
      rw [this]; simp [h, (e2 ⟨i, h⟩).2]
  have := key i
  simpa [A] using this
