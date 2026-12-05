-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_algHom_forall_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:06.893101+00:00
-- url     : https://prove2.me/submissions/5cf0dfd4-8cef-4f67-8c3d-32a1497bd903

import Mathlib
import Theorems.hex_c7.hex_83.Thm_WeilConjectures_Etale_exists_etale_algHom_mem_range

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_algHom_forall_mem_range`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open Polynomial

namespace WeilConjectures.Etale

universe u v

set_option backward.isDefEq.respectTransparency false in

/-- Simple roots of a polynomial in a field are reached by an étale algebra -/
theorem _root_.solution {A : Type u} {Ω : Type v} [CommRing A] [Field Ω]
    [Algebra A Ω] (F : A[X]) (hlc : algebraMap A Ω F.leadingCoeff ≠ 0) (l : List Ω)
    (hl : ∀ γ ∈ l, aeval γ F = 0 ∧ aeval γ (derivative F) ≠ 0) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω), ∀ γ ∈ l, γ ∈ φ.range := by
  induction l with
  | nil => exact ⟨A, inferInstance, inferInstance, inferInstance, Algebra.ofId A Ω, by simp⟩
  | cons γ l ih =>
    obtain ⟨A₁, _, _, _, φ₁, h₁⟩ := ih (fun δ hδ ↦ hl δ (List.mem_cons_of_mem _ hδ))
    let _ : Algebra A₁ Ω := φ₁.toRingHom.toAlgebra
    have _ : IsScalarTower A A₁ Ω := IsScalarTower.of_algebraMap_eq (fun a ↦ (φ₁.commutes a).symm)
    have hlc₁ : algebraMap A₁ Ω (F.map (algebraMap A A₁)).leadingCoeff ≠ 0 := by
      by_cases h0 : algebraMap A A₁ F.leadingCoeff = 0
      · exfalso
        apply hlc
        rw [IsScalarTower.algebraMap_apply A A₁ Ω, h0, map_zero]
      · rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ h0, ← IsScalarTower.algebraMap_apply]
        exact hlc
    obtain ⟨A₂, _, _, _, φ₂, h₂⟩ := exists_etale_algHom_mem_range (F.map (algebraMap A A₁)) γ
      (by rw [aeval_map_algebraMap]; exact (hl γ List.mem_cons_self).1)
      (by rw [derivative_map, aeval_map_algebraMap]; exact (hl γ List.mem_cons_self).2) hlc₁
    let _ : Algebra A A₂ := ((algebraMap A₁ A₂).comp (algebraMap A A₁)).toAlgebra
    have _ : IsScalarTower A A₁ A₂ := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    have _ : Algebra.Etale A A₂ := Algebra.Etale.comp A A₁ A₂
    refine ⟨A₂, inferInstance, inferInstance, inferInstance, φ₂.restrictScalars A, ?_⟩
    intro δ hδ
    rcases List.mem_cons.1 hδ with rfl | hδ
    · obtain ⟨y, hy⟩ := h₂
      exact ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := h₁ δ hδ
      refine ⟨algebraMap A₁ A₂ y, ?_⟩
      change φ₂ (algebraMap A₁ A₂ y) = δ
      rw [φ₂.commutes]
      exact hy

end WeilConjectures.Etale

end
