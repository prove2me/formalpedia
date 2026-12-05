-- Prove2me | Definitions.hex_09.hex_2c.Def_WeilConjectures_GaloisCohomology_Inflation
-- name    : WeilConjectures_GaloisCohomology_Inflation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:26.526782+00:00
-- url     : https://prove2.me/theorems/092cc6ff-f4e6-5f5e-8626-d15b1ad713d5
-- title:
--   Coinduced modules for dimension shifting in group cohomology
-- statement:
--   For a group $G$, a commutative ring $k$ and a $k$-module $A$, `freeMod A` is the representation of $G$ on functions $G\to A$ by right translation, $(g\cdot f)(x)=f(xg)$ (the coinduced module). Auxiliary: exactness of short complexes of representations is tested on elements (`rep_exact_iff`); the quotient-to-invariants functor preserves zero morphisms.
-- source:
--   Serre, Local Fields, Ch. VII, §1–2 (coinduced modules); Neukirch–Schmidt–Wingberg, Cohomology of Number Fields, I.3; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_ae.Def_WeilConjectures_GaloisCohomology_Transfer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coinduced modules for dimension shifting in group cohomology -/

noncomputable section

universe u

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {k G : Type u} [CommRing k] [Group G]

section Coinduced

variable (A : Rep.{u} k G)

abbrev freeMod : Rep.{u} k G := coindRes ⊥ A

def freeMk (f : G → A) : freeMod A :=
  ⟨f, fun s h ↦ by
    obtain ⟨s, hs⟩ := s
    rw [Subgroup.mem_bot] at hs
    subst hs
    change f (1 * h) = (A.ρ 1) (f h)
    simp⟩

@[simp] lemma freeMk_val (f : G → A) : (freeMk A f).1 = f := rfl

lemma freeMod_ρ_apply (g : G) (f : freeMod A) (x : G) : ((freeMod A).ρ g f).1 x = f.1 (x * g) :=
  rfl

variable (H : Subgroup G) [H.Normal]

end Coinduced

section Exactness

lemma rep_exact_iff {K : Type u} [Group K] (S : ShortComplex (Rep.{u} k K)) :
    S.Exact ↔ ∀ x₂ : S.X₂, S.g.hom x₂ = 0 → ∃ x₁ : S.X₁, S.f.hom x₁ = x₂ := by
  rw [← S.exact_map_iff_of_faithful (forget₂ (Rep.{u} k K) (ModuleCat k)),
    ShortComplex.moduleCat_exact_iff]
  rfl

set_option backward.isDefEq.respectTransparency false in

lemma epi_map_zero {K : Type u} [Group K] {S : ShortComplex (Rep.{u} k K)} (hS : S.ShortExact)
    (h1 : IsZero (groupCohomology S.X₁ 1)) :
    Epi (groupCohomology.map (MonoidHom.id K) S.g 0) := by
  have hE := (groupCohomology.map_cochainsFunctor_shortExact hS).homology_exact₃ 0 1 rfl
  have := hE.epi_f (h1.eq_of_tgt _ _)
  exact this

variable (A : Rep.{u} k G)

lemma mono_unitHom : Mono (unitHom ⊥ A) := by
  rw [Rep.mono_iff_injective]
  intro a b h
  have := congr_arg (fun f ↦ f.1 1) h
  change A.ρ 1 a = A.ρ 1 b at this
  simpa using this

abbrev shiftSeq : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (unitHom ⊥ A) (cokernel.π _) (cokernel.condition _)

lemma shiftSeq_shortExact : (shiftSeq A).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := mono_unitHom A
  epi_g := inferInstance

variable (H : Subgroup G) [H.Normal]

instance quotientToInvariantsFunctor_preservesZeroMorphisms : (Rep.quotientToInvariantsFunctor k H).PreservesZeroMorphisms where
  map_zero X Y := by ext; rfl

lemma shortExact_invariants {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (h1 : IsZero (groupCohomology (Rep.res H.subtype S.X₁) 1)) :
    (S.map (Rep.quotientToInvariantsFunctor k H)).ShortExact := by
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hex := (rep_exact_iff S).1 hS.exact
  have hmono : Mono (S.map (Rep.quotientToInvariantsFunctor k H)).f := by
    rw [Rep.mono_iff_injective]
    intro a b hab
    exact Subtype.ext (hf (congr_arg Subtype.val hab))
  have hepi : Epi (S.map (Rep.quotientToInvariantsFunctor k H)).g := by
    have hres := (Rep.shortExact_res H.subtype).2 hS
    have hepi := epi_map_zero hres h1
    have hepi' : Epi ((Rep.invariantsFunctor k H).map (S.map (Rep.resFunctor H.subtype)).g) := by
      have := groupCohomology.map_id_comp_H0Iso_hom (S.map (Rep.resFunctor H.subtype)).g
      rw [← Iso.inv_comp_eq] at this
      rw [← this]
      infer_instance
    rw [Rep.epi_iff_surjective]
    exact (ModuleCat.epi_iff_surjective _).1 hepi'
  refine ⟨?_⟩
  rw [rep_exact_iff]
  intro x₂ hx₂
  obtain ⟨x₁, hx₁⟩ := hex x₂.1 (congr_arg Subtype.val hx₂)
  refine ⟨⟨x₁, fun h ↦ hf ?_⟩, Subtype.ext hx₁⟩
  have := Rep.hom_comm_apply S.f h.1 x₁
  change S.f.hom (S.X₁.ρ h.1 x₁) = S.f.hom x₁
  rw [this, hx₁]
  exact x₂.2 h

end Exactness

section Inflation

variable (H : Subgroup G) [H.Normal]

lemma isZero_H1_inflation_iff (A : Rep.{u} k G)
    (hA : IsZero (groupCohomology (Rep.res H.subtype A) 1)) :
    IsZero (groupCohomology (A.quotientToInvariants H) 1) ↔ IsZero (groupCohomology A 1) := by
  have hex := groupCohomology.H1InfRes_exact A H
  have : Epi (groupCohomology.H1InfRes A H).f := hex.epi_f (hA.eq_of_tgt _ _)
  have hi : IsIso (groupCohomology.H1InfRes A H).f := isIso_of_mono_of_epi _
  let e := @asIso _ _ _ _ (groupCohomology.H1InfRes A H).f hi
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end Inflation

end WeilConjectures.GaloisCohomology


