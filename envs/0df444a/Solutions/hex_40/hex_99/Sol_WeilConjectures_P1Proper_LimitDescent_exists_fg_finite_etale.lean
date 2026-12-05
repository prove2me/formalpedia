-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_fg_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:09.697776+00:00
-- url     : https://prove2.me/submissions/2b26223a-b8f0-4eea-993f-546d3bb2ba63

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit
import Definitions.hex_33.hex_e2.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy1
import Definitions.hex_71.hex_eb.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy2
import Theorems.hex_8b.hex_ff.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_eq_zero_finset
import Theorems.hex_f8.hex_bc.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_flat
import Theorems.hex_40.hex_8e.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_lift_finset

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_fg_finite_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

universe u

section Limits

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

end Limits

section Steps

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Steps

section Unramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Unramified

section Flat

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Flat

section Main

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

/-- Finite étale algebras descend to a finitely generated subalgebra -/
theorem _root_.solution [IsNoetherianRing R₀] [Algebra.FiniteType R₀ R]
    [Algebra.FiniteType R S] (hfin : Module.Finite (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S))
    (het : Algebra.Etale (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S)) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      Module.Finite (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) ∧
        Algebra.Etale (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) := by
  let _ : Algebra R₀ S := ((algebraMap R S).comp (algebraMap R₀ R)).toAlgebra
  have : IsScalarTower R₀ R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing R₀ R
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨T₁, hT₁, H₁⟩ := exists_fg_finite (R₀ := R₀) (B := B) (R := R) (S := S) hfin
  obtain ⟨T₂, hT₂, H₂⟩ := exists_fg_formallyUnramified (R₀ := R₀) (B := B) (R := R) (S := S)
    inferInstance
  obtain ⟨T₃, hT₃, H₃⟩ := exists_fg_flat (R₀ := R₀) (B := B) (R := R) (S := S) inferInstance
  refine ⟨T₁ ⊔ T₂ ⊔ T₃, (hT₁.sup hT₂).sup hT₃, fun T' hT' ↦ ?_⟩
  have h₁ : T₁ ≤ T' := le_sup_left.trans (le_sup_left.trans hT')
  have h₂ : T₂ ≤ T' := le_sup_right.trans (le_sup_left.trans hT')
  have h₃ : T₃ ≤ T' := le_sup_right.trans hT'
  have := H₂ T' h₂
  have := H₃ T' h₃
  exact ⟨H₁ T' h₁, Algebra.Etale.of_formallyUnramified_of_flat⟩

end Main

end WeilConjectures.P1Proper.LimitDescent
end

end
