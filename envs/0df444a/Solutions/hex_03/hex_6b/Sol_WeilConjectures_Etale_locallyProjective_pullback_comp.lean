-- Prove2me | solution 1 for WeilConjectures.Etale.locallyProjective_pullback_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:59.940425+00:00
-- url     : https://prove2.me/submissions/0eb926a8-16fd-4345-b483-61eda1feec0d

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Theorems.hex_15.hex_fb.Thm_AlgebraicGeometry_exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.locallyProjective_pullback_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Locally projective morphisms are stable under base change and composition (in the form used for models) -/
theorem _root_.solution {K : Type} [Field K] {X Y S Q : Scheme.{0}} (f : X ⟶ Y)
    (g : Y ⟶ S) (q : Q ⟶ S) (hf : LocallyProjective K f) (hq : LocallyProjective K q) :
    LocallyProjective K (pullback.fst (f ≫ g) q ≫ f) := by
  intro y
  obtain ⟨A, _, _, _, u, _, N, jP, _, ⟨a, ha⟩, hj⟩ := hf y
  obtain ⟨A₂, _, _, _, u₂, _, M, jQ, _, ⟨a₂, ha₂⟩, hjQ⟩ := hq (g y)
  have hW : IsOpen (Set.range u ∩ g ⁻¹' Set.range u₂) :=
    u.isOpenEmbedding.isOpen_range.inter (u₂.isOpenEmbedding.isOpen_range.preimage g.continuous)
  obtain ⟨_, ⟨V', hV', rfl⟩, hyV, hsub⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y ∈ Set.range u ∩ g ⁻¹' Set.range u₂ from ⟨⟨a, ha⟩, ⟨a₂, ha₂⟩⟩) hW
  let B : Type := Γ(Y, V')
  let uB : Spec (.of B) ⟶ Y := hV'.fromSpec
  have hrB : ∀ z, uB z ∈ (V' : Set Y) := fun z ↦ by rw [← hV'.range_fromSpec]; exact ⟨z, rfl⟩
  have hr1 : Set.range uB ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩; exact (hsub (hrB z)).1
  have hr2 : Set.range (uB ≫ g) ⊆ Set.range u₂ := by
    rintro _ ⟨z, rfl⟩; exact (hsub (hrB z)).2

  let t := IsOpenImmersion.lift u uB hr1
  let h : Spec (.of B) ⟶ Spec (.of K) := t ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let φ := Spec.preimage h
  let _ : Algebra K B := φ.hom.toAlgebra
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap K B)) = h := by
    change Spec.map (CommRingCat.ofHom φ.hom) = h
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hft : Algebra.FiniteType K B := by
    have : LocallyOfFiniteType h := inferInstance
    rw [← hspec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
    exact RingHom.finiteType_algebraMap.mp this

  obtain ⟨m₁, hm₁, hm₁π⟩ := WeilConjectures.TraceFormula.Glue.exists_closed_PN_of_chart f uB u N jP hj hr1
  obtain ⟨m₂, hm₂, hm₂π⟩ :=
    WeilConjectures.TraceFormula.Glue.exists_closed_PN_of_chart q (uB ≫ g) u₂ M jQ hjQ hr2
  let f' := pullback.fst uB f
  let g' := pullback.fst (uB ≫ g) q
  obtain ⟨K', ι, -, hι, hιπ⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion f' g' N m₁ hm₁
      (by rw [← WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; exact hm₁π) M m₂ hm₂
      (by rw [← WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; exact hm₂π)

  let ψ : pullback f' g' ⟶ pullback (f ≫ g) q :=
    pullback.lift (pullback.fst f' g' ≫ pullback.snd uB f) (pullback.snd f' g' ≫ pullback.snd (uB ≫ g) q) (by
      rw [Category.assoc, ← Category.assoc (pullback.snd uB f), ← pullback.condition, Category.assoc,
        Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition, Category.assoc])
  have hψ₁ : ψ ≫ pullback.fst (f ≫ g) q = pullback.fst f' g' ≫ pullback.snd uB f := pullback.lift_fst _ _ _
  have hψ₂ : ψ ≫ pullback.snd (f ≫ g) q = pullback.snd f' g' ≫ pullback.snd (uB ≫ g) q :=
    pullback.lift_snd _ _ _
  have hbig : IsPullback (pullback.fst f' g') (ψ ≫ pullback.snd (f ≫ g) q) (pullback.snd uB f ≫ f ≫ g) q := by
    have h0 := (IsPullback.of_hasPullback f' g').paste_vert (IsPullback.of_hasPullback (uB ≫ g) q)
    rw [hψ₂]
    convert h0 using 1
    change pullback.snd uB f ≫ f ≫ g = pullback.fst uB f ≫ uB ≫ g
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  have hL : IsPullback (pullback.fst f' g') ψ (pullback.snd uB f) (pullback.fst (f ≫ g) q) :=
    IsPullback.of_bot hbig hψ₁.symm (IsPullback.of_hasPullback (f ≫ g) q)
  have hX : IsPullback (pullback.fst f' g' ≫ f') ψ uB (pullback.fst (f ≫ g) q ≫ f) :=
    hL.paste_horiz (IsPullback.of_hasPullback uB f)
  have : IsClosedImmersion ι := hι
  refine ⟨B, _, _, hft, uB, inferInstance, K', hX.isoPullback.inv ≫ ι, inferInstance, ?_, ?_⟩
  · rw [hV'.range_fromSpec]; exact hyV
  · rw [Category.assoc, WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π, hιπ, hX.isoPullback_inv_fst]

end WeilConjectures.Etale
end

end
