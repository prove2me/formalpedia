-- Prove2me | solution 1 for AlgebraicGeometry.mem_connectedComponentIn_fibre_pullback_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:42.20716+00:00
-- url     : https://prove2.me/submissions/d185b0d4-c4fa-4905-baa9-824233cd017f

import Mathlib
import Theorems.hex_9a.hex_86.Thm_GlobalTheory_T_mem_connectedComponentIn_fibre_iff_of_isPullback
import Theorems.hex_9a.hex_73.Thm_GlobalTheory_preimage_connectedComponent_rationalPoint_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.mem_connectedComponentIn_fibre_pullback_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- $X^0$ commutes with base change -/
theorem _root_.solution
    {X Y Y' : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) (g : Y' ⟶ Y)
    (x' : ↥(pullback f g)) :
    x' ∈ connectedComponentIn (pullback.snd f g ⁻¹' {pullback.snd f g x'})
        (pullback.lift (g ≫ σ) (𝟙 Y')
          (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) (pullback.snd f g x')) ↔
      pullback.fst f g x' ∈
        connectedComponentIn (f ⁻¹' {f (pullback.fst f g x')}) (σ (f (pullback.fst f g x'))) := by
  have hfx : f (pullback.fst f g x') = g (pullback.snd f g x') := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  rw [hfx]
  obtain ⟨y', hy'⟩ : ∃ y', y' = pullback.snd f g x' := ⟨_, rfl⟩
  rw [← hy']
  have hσ'w : (g ≫ σ) ≫ f = 𝟙 Y' ≫ g := by
    rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]
  let σ' : Y' ⟶ pullback f g := pullback.lift (g ≫ σ) (𝟙 Y') hσ'w
  change x' ∈ connectedComponentIn (pullback.snd f g ⁻¹' {y'}) (σ' y') ↔ _
  have hσ'snd : σ' ≫ pullback.snd f g = 𝟙 Y' := pullback.lift_snd _ _ _
  have hσ'fst : σ' ≫ pullback.fst f g = g ≫ σ := pullback.lift_fst _ _ _

  let ρ : Spec (Y'.residueField y') ⟶ Spec (Y.residueField (g y')) := Spec.map (g.residueFieldMap y')
  have hρ : ρ ≫ Y.fromSpecResidueField (g y') = Y'.fromSpecResidueField y' ≫ g :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g y'
  have hF : IsPullback (pullback.fst f (Y.fromSpecResidueField (g y')))
      (pullback.snd f (Y.fromSpecResidueField (g y'))) f (Y.fromSpecResidueField (g y')) :=
    IsPullback.of_hasPullback _ _
  have hF' : IsPullback (pullback.fst (pullback.snd f g) (Y'.fromSpecResidueField y'))
      (pullback.snd (pullback.snd f g) (Y'.fromSpecResidueField y')) (pullback.snd f g)
      (Y'.fromSpecResidueField y') := IsPullback.of_hasPullback _ _
  have hX' : IsPullback (pullback.fst f g) (pullback.snd f g) f g := IsPullback.of_hasPullback _ _
  have hout := hF'.paste_horiz hX'
  rw [← hρ] at hout
  let r : pullback (pullback.snd f g) (Y'.fromSpecResidueField y') ⟶
      pullback f (Y.fromSpecResidueField (g y')) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst f g) (pullback.snd _ _ ≫ ρ)
      (by rw [hout.w, Category.assoc])
  have hrfst : r ≫ pullback.fst f (Y.fromSpecResidueField (g y')) =
      pullback.fst (pullback.snd f g) (Y'.fromSpecResidueField y') ≫ pullback.fst f g :=
    pullback.lift_fst _ _ _
  have hrsnd : r ≫ pullback.snd f (Y.fromSpecResidueField (g y')) =
      pullback.snd (pullback.snd f g) (Y'.fromSpecResidueField y') ≫ ρ :=
    pullback.lift_snd _ _ _
  rw [← hrfst] at hout
  have hr : IsPullback r (pullback.snd (pullback.snd f g) (Y'.fromSpecResidueField y'))
      (pullback.snd f (Y.fromSpecResidueField (g y'))) ρ :=
    IsPullback.of_right hout hrsnd hF

  let eF : Spec (Y.residueField (g y')) ⟶ pullback f (Y.fromSpecResidueField (g y')) :=
    pullback.lift (Y.fromSpecResidueField (g y') ≫ σ) (𝟙 _)
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  let eF' : Spec (Y'.residueField y') ⟶ pullback (pullback.snd f g) (Y'.fromSpecResidueField y') :=
    pullback.lift (Y'.fromSpecResidueField y' ≫ σ') (𝟙 _)
      (by rw [Category.assoc, hσ'snd, Category.comp_id, Category.id_comp])
  have heF : eF ≫ pullback.snd f (Y.fromSpecResidueField (g y')) = 𝟙 _ := pullback.lift_snd _ _ _
  have heF' : eF' ≫ pullback.snd (pullback.snd f g) (Y'.fromSpecResidueField y') = 𝟙 _ :=
    pullback.lift_snd _ _ _
  have hee : eF' ≫ r = ρ ≫ eF := by
    apply pullback.hom_ext
    · rw [Category.assoc, hrfst, Category.assoc]
      simp only [eF, eF', pullback.lift_fst_assoc, Category.assoc, hσ'fst, pullback.lift_fst]
      rw [reassoc_of% hρ]
    · rw [Category.assoc, hrsnd, ← Category.assoc, heF', Category.id_comp, Category.assoc, heF,
        Category.comp_id]
  have hcomp0 := GlobalTheory.preimage_connectedComponent_rationalPoint_baseChange
    (Y.residueField (g y')) (Y'.residueField y') _ _
    (pullback.snd f (Y.fromSpecResidueField (g y')))
    (pullback.snd (pullback.snd f g) (Y'.fromSpecResidueField y')) ρ r eF eF' inferInstance hr heF
    heF' hee
  have hcomp : r ⁻¹' connectedComponent (eF default) = connectedComponent (eF' default) := by
    have hd : ∀ a b : Spec (Y.residueField (g y')), eF a = eF b := fun a b => by
      rw [Subsingleton.elim a b]
    have hd' : ∀ a b : Spec (Y'.residueField y'), eF' a = eF' b := fun a b => by
      rw [Subsingleton.elim a b]
    exact (congrArg (fun z => r ⁻¹' connectedComponent z) (hd _ _)).trans
      (hcomp0.trans (congrArg connectedComponent (hd' _ _)))
  have hfstF : ∀ s, pullback.fst f (Y.fromSpecResidueField (g y')) (eF s) = σ (g y') := by
    intro s
    rw [← Scheme.Hom.comp_apply eF, pullback.lift_fst, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  have hfstF' : ∀ s, pullback.fst (pullback.snd f g) (Y'.fromSpecResidueField y') (eF' s) = σ' y' := by
    intro s
    rw [← Scheme.Hom.comp_apply eF', pullback.lift_fst, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  have hX := GlobalTheory.T.mem_connectedComponentIn_fibre_iff_of_isPullback X Y f σ (g y') _
    (pullback.snd f (Y.fromSpecResidueField (g y'))) (pullback.fst f (Y.fromSpecResidueField (g y')))
    (eF default) hF (hfstF default)
  have hX'' := GlobalTheory.T.mem_connectedComponentIn_fibre_iff_of_isPullback _ Y'
    (pullback.snd f g) σ' y' _
    (pullback.snd (pullback.snd f g) (Y'.fromSpecResidueField y'))
    (pullback.fst (pullback.snd f g) (Y'.fromSpecResidueField y'))
    (eF' default) hF' (hfstF' default)
  obtain ⟨p', hp'1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f g)
    (g := Y'.fromSpecResidueField y') x' default
    (by rw [Scheme.fromSpecResidueField_apply, hy'])
  have hfst : pullback.fst f (Y.fromSpecResidueField (g y')) (r p') = pullback.fst f g x' := by
    rw [← Scheme.Hom.comp_apply r, hrfst, Scheme.Hom.comp_apply, hp'1]
  rw [← hp'1, hX'' p', ← hcomp, Set.mem_preimage, ← hX (r p'), hfst, hp'1]

end
