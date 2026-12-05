-- Prove2me | solution 1 for WeilConjectures.Etale.EmbedGlobal.exists_finset_of_local_closeds
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:41.743129+00:00
-- url     : https://prove2.me/submissions/7553f328-8ea1-45d2-9c5d-70fd3471e112

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EmbedGlobal.exists_finset_of_local_closeds`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

namespace WeilConjectures.Etale.EmbedGlobal

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] {ι : Type*}

/-- On a noetherian quasi-sober space, generization-local properties are covered by finitely many indices -/
theorem _root_.solution (P : ι → X → Prop)
    (h : ∀ x : X, ∃ i, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → P i y) :
    ∃ s : Finset ι, ∀ y : X, ∃ i ∈ s, P i y := by
  classical
  suffices H : ∀ Z : Closeds X, ∃ s : Finset ι, ∀ y ∈ (Z : Set X), ∃ i ∈ s, P i y by
    obtain ⟨s, hs⟩ := H ⊤
    exact ⟨s, fun y ↦ hs y trivial⟩
  intro Z
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
    by_cases hne : (Z : Set X).Nonempty
    swap
    · refine ⟨∅, fun y hy ↦ absurd ⟨y, hy⟩ hne⟩
    by_cases hirr : IsPreirreducible (Z : Set X)
    · have hI : IsIrreducible (Z : Set X) := ⟨hne, hirr⟩
      have hgen := hI.isGenericPoint_genericPoint_closure
      rw [Z.isClosed.closure_eq] at hgen
      set x := hI.genericPoint
      obtain ⟨i, O, hO, hxO, hP⟩ := h x
      let Z' : Closeds X := ⟨(Z : Set X) ∩ Oᶜ, Z.isClosed.inter hO.isClosed_compl⟩
      have hlt : Z' < Z := by
        refine lt_of_le_of_ne (fun y hy ↦ hy.1) fun heq ↦ ?_
        have : x ∈ (Z' : Set X) := by rw [heq]; exact hgen.mem
        exact this.2 hxO
      obtain ⟨s, hs⟩ := ih Z' hlt
      refine ⟨insert i s, fun y hy ↦ ?_⟩
      by_cases hyO : y ∈ O
      · exact ⟨i, Finset.mem_insert_self _ _, hP y hyO (hgen.specializes hy)⟩
      · obtain ⟨j, hj, hPj⟩ := hs y ⟨hy, hyO⟩
        exact ⟨j, Finset.mem_insert_of_mem hj, hPj⟩
    · simp only [IsPreirreducible, not_forall] at hirr
      obtain ⟨u, v, hu, hv, ⟨a, haZ, hau⟩, ⟨b, hbZ, hbv⟩, huv⟩ := hirr
      let Z₁ : Closeds X := ⟨(Z : Set X) ∩ uᶜ, Z.isClosed.inter hu.isClosed_compl⟩
      let Z₂ : Closeds X := ⟨(Z : Set X) ∩ vᶜ, Z.isClosed.inter hv.isClosed_compl⟩
      have h₁ : Z₁ < Z := by
        refine lt_of_le_of_ne (fun y hy ↦ hy.1) fun heq ↦ ?_
        have : a ∈ (Z₁ : Set X) := by rw [heq]; exact haZ
        exact this.2 hau
      have h₂ : Z₂ < Z := by
        refine lt_of_le_of_ne (fun y hy ↦ hy.1) fun heq ↦ ?_
        have : b ∈ (Z₂ : Set X) := by rw [heq]; exact hbZ
        exact this.2 hbv
      obtain ⟨s₁, hs₁⟩ := ih Z₁ h₁
      obtain ⟨s₂, hs₂⟩ := ih Z₂ h₂
      refine ⟨s₁ ∪ s₂, fun y hy ↦ ?_⟩
      by_cases hyu : y ∈ u
      · have hyv : y ∉ v := fun hyv ↦ huv ⟨y, hy, hyu, hyv⟩
        obtain ⟨j, hj, hPj⟩ := hs₂ y ⟨hy, hyv⟩
        exact ⟨j, Finset.mem_union_right _ hj, hPj⟩
      · obtain ⟨j, hj, hPj⟩ := hs₁ y ⟨hy, hyu⟩
        exact ⟨j, Finset.mem_union_left _ hj, hPj⟩

end WeilConjectures.Etale.EmbedGlobal

end
