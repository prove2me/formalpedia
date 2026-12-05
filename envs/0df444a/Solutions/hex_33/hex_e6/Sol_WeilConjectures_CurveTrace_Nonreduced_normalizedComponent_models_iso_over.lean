-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_models_iso_over
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:48.593554+00:00
-- url     : https://prove2.me/submissions/822f5a46-cb9f-4e29-b43a-4929563ab91b

import Mathlib
import Theorems.hex_a9.hex_5c.Thm_WeilConjectures_Etale_Embed_isIso_residueFieldMap_of_isPreimmersion
import Theorems.hex_42.hex_4f.Thm_WeilConjectures_CurveTrace_CurveExtension_extend_generic
import Theorems.hex_d8.hex_05.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_common_image
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_models_iso_over`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem isIso_generic_residue (Z : Scheme.{0}) [IsIntegral Z] :
    IsIso (Z.residue (genericPoint Z)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨RingHom.injective (Z.residue (genericPoint Z)).hom, Z.residue_surjective _⟩

private theorem genericMap_dominant (Z : Scheme.{0}) [IsIntegral Z] :
    IsDominant (genericMap Z) := by
  refine ⟨fun z => ?_⟩
  have h : genericPoint Z ∈ Set.range (genericMap Z) :=
    ⟨IsLocalRing.closedPoint Z.functionField, Scheme.fromSpecStalk_closedPoint⟩
  exact closure_mono (Set.singleton_subset_iff.mpr h)
    (specializes_iff_mem_closure.mp (genericPoint_specializes z))

private theorem genericModel_comparison
    {A B C : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (a : A ⟶ C) (b : B ⟶ C) (y : C)
    (ha : a (genericPoint A) = y) (hb : b (genericPoint B) = y)
    (hRa : IsIso (a.residueFieldMap (genericPoint A)))
    (hRb : IsIso (b.residueFieldMap (genericPoint B))) :
    ∃ e : Spec A.functionField ≅ Spec B.functionField,
      e.hom ≫ genericMap B ≫ b = genericMap A ≫ a := by
  have mk (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ C)
      (hf : f (genericPoint X) = y) (hR : IsIso (f.residueFieldMap (genericPoint X))) :
      ∃ e : Spec X.functionField ≅ Spec (C.residueField y),
        e.hom ≫ C.fromSpecResidueField y = genericMap X ≫ f := by
    let u := Spec.map (X.residue (genericPoint X))
    have : IsIso (X.residue (genericPoint X)) := isIso_generic_residue X
    have hu : IsIso u := inferInstance
    let v := Spec.map (f.residueFieldMap (genericPoint X)) ≫
      Spec.map (C.residueFieldCongr hf.symm).hom
    have hv : IsIso v := inferInstance
    refine ⟨(asIso u).symm ≪≫ asIso v, ?_⟩
    have h : v ≫ C.fromSpecResidueField y = u ≫ genericMap X ≫ f := by
      dsimp only [v]
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
        f.SpecMap_residueFieldMap_fromSpecResidueField (genericPoint X)]
      exact Category.assoc _ _ _
    change inv u ≫ v ≫ C.fromSpecResidueField y = _
    rw [h, IsIso.inv_hom_id_assoc]
  obtain ⟨eA,hA⟩ := mk A a ha hRa
  obtain ⟨eB,hB⟩ := mk B b hb hRb
  refine ⟨eA ≪≫ eB.symm, ?_⟩
  change (eA.hom ≫ eB.inv) ≫ genericMap B ≫ b = _
  rw [← hB, Category.assoc, eB.inv_hom_id_assoc, hA]

/-- Two normalizations of a component are isomorphic over the reduction -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (D E : NormalizedComponents j p)
    (i : irreducibleComponents X) :
    ∃ e : D.curve i ≅ E.curve i, e.hom ≫ E.map i = D.map i := by
  obtain ⟨C,v,hv,a,b,ha,hb,hsep⟩ := normalizedComponent_common_image D E i
  have : IsClosedImmersion v := hv
  let A := D.curve i
  let B := E.curve i
  have : IsIntegral A := D.integral i
  have : IsIntegral B := E.integral i
  let c := v ≫ reductionInclusion P ≫ p
  have : IsSeparated c := hsep
  have haP : IsProper (a ≫ c) := by
    dsimp only [c]
    rw [← Category.assoc a v,ha]
    exact D.proper i
  have hbP : IsProper (b ≫ c) := by
    dsimp only [c]
    rw [← Category.assoc b v,hb]
    exact E.proper i
  have haS : SmoothOfRelativeDimension 1 (a ≫ c) := by
    dsimp only [c]
    rw [← Category.assoc a v,ha]
    exact D.smooth i
  have hbS : SmoothOfRelativeDimension 1 (b ≫ c) := by
    dsimp only [c]
    rw [← Category.assoc b v,hb]
    exact E.smooth i
  have hη : a (genericPoint A) = b (genericPoint B) := by
    apply v.isClosedEmbedding.injective
    apply (reductionInclusion_isHomeomorph P).injective
    have hA := D.generic_image i
    have hB := E.generic_image i
    change reductionInclusion P ((a ≫ v) (genericPoint A)) =
      reductionInclusion P ((b ≫ v) (genericPoint B))
    rw [ha,hb]
    exact hA.trans hB.symm
  have haRes : IsIso (a.residueFieldMap (genericPoint A)) := by
    have h : IsIso ((a ≫ v).residueFieldMap (genericPoint A)) := by
      rw [ha]
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (D.generic_residue i)
    have hcomp : IsIso (v.residueFieldMap (a (genericPoint A)) ≫
        a.residueFieldMap (genericPoint A)) := by
      rw [← Scheme.residueFieldMap_comp]
      exact h
    have hvRes : IsIso (v.residueFieldMap (a (genericPoint A))) :=
      WeilConjectures.Etale.Embed.isIso_residueFieldMap_of_isPreimmersion v _
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hvRes hcomp
  have hbRes : IsIso (b.residueFieldMap (genericPoint B)) := by
    have h : IsIso ((b ≫ v).residueFieldMap (genericPoint B)) := by
      rw [hb]
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (E.generic_residue i)
    have hcomp : IsIso (v.residueFieldMap (b (genericPoint B)) ≫
        b.residueFieldMap (genericPoint B)) := by
      rw [← Scheme.residueFieldMap_comp]
      exact h
    have hvRes : IsIso (v.residueFieldMap (b (genericPoint B))) :=
      WeilConjectures.Etale.Embed.isIso_residueFieldMap_of_isPreimmersion v _
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hvRes hcomp
  obtain ⟨e, he⟩ := genericModel_comparison a b _ hη rfl haRes hbRes
  have he' : e.inv ≫ genericMap A ≫ a = genericMap B ≫ b := by
    rw [← he, Iso.inv_hom_id_assoc]
  have h₁ : (e.hom ≫ genericMap B) ≫ (b ≫ c) = genericMap A ≫ (a ≫ c) := by
    simpa only [Category.assoc] using congrArg (fun r => r ≫ c) he
  have h₂ : (e.inv ≫ genericMap A) ≫ (a ≫ c) = genericMap B ≫ (b ≫ c) := by
    simpa only [Category.assoc] using congrArg (fun r => r ≫ c) he'
  obtain ⟨g,hg,hgη⟩ := WeilConjectures.CurveTrace.CurveExtension.extend_generic
    (a ≫ c) (b ≫ c) (e.hom ≫ genericMap B) h₁
  obtain ⟨h,hh,hhη⟩ := WeilConjectures.CurveTrace.CurveExtension.extend_generic
    (b ≫ c) (a ≫ c) (e.inv ≫ genericMap A) h₂
  have : IsDominant (genericMap A) := genericMap_dominant A
  have : IsDominant (genericMap B) := genericMap_dominant B
  have hga : g ≫ b = a :=
    ext_of_isDominant_of_isSeparated c (by simpa only [Category.assoc] using hg)
      (genericMap A) (by rw [← Category.assoc,hgη,Category.assoc,he])
  have hgh : g ≫ h = 𝟙 A := by
    refine ext_of_isDominant_of_isSeparated (a ≫ c) (by rw [Category.assoc, hh, hg]; exact (Category.id_comp (a ≫ c)).symm) (genericMap A) ?_
    rw [← Category.assoc,hgη,Category.assoc,hhη,Iso.hom_inv_id_assoc,Category.comp_id]
  have hhg : h ≫ g = 𝟙 B := by
    refine ext_of_isDominant_of_isSeparated (b ≫ c) (by rw [Category.assoc, hg, hh]; exact (Category.id_comp (b ≫ c)).symm) (genericMap B) ?_
    rw [← Category.assoc,hhη,Category.assoc,hgη,Iso.inv_hom_id_assoc,Category.comp_id]
  refine ⟨⟨g,h,hgh,hhg⟩, ?_⟩
  change g ≫ E.map i = D.map i
  rw [← hb,← Category.assoc,hga,ha]

end WeilConjectures.CurveTrace.Nonreduced
end

end
