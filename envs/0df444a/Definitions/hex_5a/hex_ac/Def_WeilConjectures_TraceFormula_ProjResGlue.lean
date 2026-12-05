-- Prove2me | Definitions.hex_5a.hex_ac.Def_WeilConjectures_TraceFormula_ProjResGlue
-- name    : WeilConjectures_TraceFormula_ProjResGlue
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:13.292722+00:00
-- url     : https://prove2.me/theorems/5aaca26d-11b5-52da-8f23-531493272ab8
-- title:
--   Restriction maps as maps of derived Hom groups
-- statement:
--   Restriction $H^q(Z,F)\to H^q(Z_0,i^*F)$ is the map induced by $i^*$ on $\operatorname{Hom}(\mathbb Z,F[q])$ in the derived category (`bijective_res_iff`); bijectivity is stable under shifts, and the pullback preserves bounds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso
import Definitions.hex_47.hex_16.Def_WeilConjectures_TraceFormula_ProjDevissageGE

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps as maps of derived Hom groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Shift

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

theorem bijective_mapHom_shift_iff (W X : 𝒞) (a : ℤ) :
    Function.Bijective (mapHom Φ (W⟦a⟧) (X⟦a⟧)) ↔ Function.Bijective (mapHom Φ W X) := by
  let S := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor 𝒞 a))
  let SD := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor 𝒟 a))
  have hc : mapHom Φ (W⟦a⟧) (X⟦a⟧) ∘ (shiftFunctor 𝒞 a).map =
      (fun b ↦ (Φ.commShiftIso a).hom.app W ≫ b ≫ (Φ.commShiftIso a).inv.app X) ∘
        (shiftFunctor 𝒟 a).map ∘ mapHom Φ W X := by
    funext f
    change Φ.map (f⟦a⟧') = (Φ.commShiftIso a).hom.app W ≫ (Φ.map f)⟦a⟧' ≫
      (Φ.commShiftIso a).inv.app X
    rw [← Functor.commShiftIso_hom_naturality_assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [← Function.Bijective.of_comp_iff _ (S.map_bijective W X), hc,
    Function.Bijective.of_comp_iff' (bijective_conj _ _),
    Function.Bijective.of_comp_iff' (SD.map_bijective _ _)]

variable {Φ} {V : 𝒞}

theorem ΦGood.of_forall {X : 𝒞} (h : ∀ q : ℤ, Function.Bijective (mapHom Φ V (X⟦q⟧))) :
    ΦGood Φ V X := fun n k ↦
  bijective_of_iso ((shiftFunctorAdd' 𝒞 (k - n) n k (by omega)).app X).symm
    ((bijective_mapHom_shift_iff Φ V _ n).2 (h (k - n)))

end Shift

section Gabber

open Abelian DerivedCategory

universe w w' t t' u u' v v'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜] [HasDerivedCategory.{t} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] [HasDerivedCategory.{t'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)

lemma res_hom (F : 𝒜) (q : ℕ) (x : Ext O F q) :
    (Gabber.res R τ F q x).hom = ((singleFunctor ℬ 0).map τ ≫
      (R.mapDerivedCategorySingleFunctor 0).inv.app O) ≫ R.mapDerivedCategory.map x.hom ≫
        ((R.mapDerivedCategory.commShiftIso (q : ℤ)).hom.app _ ≫
          ((R.mapDerivedCategorySingleFunctor 0).hom.app F)⟦(q : ℤ)⟧') := by
  rw [Gabber.res_apply, Ext.comp_hom, Ext.mk₀_hom, Ext.mapExactFunctor_hom, ShiftedHom.mk₀_comp]
  simp only [ShiftedHom.map, Category.assoc]

theorem bijective_res_iff [IsIso τ] (F : 𝒜) (q : ℕ) :
    Function.Bijective (Gabber.res R τ F q) ↔
      Function.Bijective (mapHom R.mapDerivedCategory ((singleFunctor 𝒜 0).obj O)
        (((singleFunctor 𝒜 0).obj F)⟦(q : ℤ)⟧)) := by
  have hc : (Ext.homEquiv ∘ Gabber.res R τ F q : Ext O F q → _) =
      (fun b ↦ ((singleFunctor ℬ 0).map τ ≫ (R.mapDerivedCategorySingleFunctor 0).inv.app O) ≫
        b ≫ ((R.mapDerivedCategory.commShiftIso (q : ℤ)).hom.app _ ≫
          ((R.mapDerivedCategorySingleFunctor 0).hom.app F)⟦(q : ℤ)⟧')) ∘
        mapHom R.mapDerivedCategory _ _ ∘ Ext.homEquiv := by
    funext x
    exact res_hom R τ F q x
  rw [← Function.Bijective.of_comp_iff' Ext.homEquiv.bijective, hc,
    Function.Bijective.of_comp_iff' (bijective_conj _ _),
    Function.Bijective.of_comp_iff _ Ext.homEquiv.bijective]

end Gabber

section TExact

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

theorem isGE_mapDerivedCategory_obj (X : DerivedCategory 𝒜) (b : ℤ) (hX : X.IsGE b) :
    (G.mapDerivedCategory.obj X).IsGE b := by
  obtain ⟨K, e, hK⟩ := TStructure.t.ge_of_isGE X b
  have : CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex _).obj K) b := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact G.map_isZero (K.isZero_of_isStrictlyGE b i hi)
  have : (Q.obj ((G.mapHomologicalComplex _).obj K)).IsGE b := inferInstance
  exact TStructure.t.isGE_of_iso (X := Q.obj ((G.mapHomologicalComplex _).obj K))
    ((G.mapDerivedCategoryFactors.app K).symm ≪≫ G.mapDerivedCategory.mapIso e.symm) b

theorem isLE_mapDerivedCategory_obj (X : DerivedCategory 𝒜) (b : ℤ) (hX : X.IsLE b) :
    (G.mapDerivedCategory.obj X).IsLE b := by
  obtain ⟨K, e, hK⟩ := TStructure.t.le_of_isLE X b
  have : CochainComplex.IsStrictlyLE ((G.mapHomologicalComplex _).obj K) b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact G.map_isZero (K.isZero_of_isStrictlyLE b i hi)
  have : (Q.obj ((G.mapHomologicalComplex _).obj K)).IsLE b := inferInstance
  exact TStructure.t.isLE_of_iso (X := Q.obj ((G.mapHomologicalComplex _).obj K))
    ((G.mapDerivedCategoryFactors.app K).symm ≪≫ G.mapDerivedCategory.mapIso e.symm) b

end TExact

section Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {Z Z' : Scheme.{0}} (i : Z' ⟶ Z)

/-- The comparison of constant sheaves along `i` is an isomorphism. Registered as an instance. -/
instance isIso_tau : IsIso (GabberAffine.tau i) := by
  unfold GabberAffine.tau
  infer_instance

lemma isGE_res_obj (X : DerivedCategory (SmallEtaleAbelianSheaf Z)) (b : ℤ) (hX : X.IsGE b) :
    ((res i).obj X).IsGE b :=
  isGE_mapDerivedCategory_obj _ X b hX

/-- The free sheaf on `T` in degree 0 is concentrated in degrees `≤ 0`. Registered as an instance. -/
instance isLE_VT (T : SmallEtaleSite Z) : (VT T).IsLE 0 :=
  inferInstanceAs (((singleFunctor _ 0).obj (freeSheaf (smallEtaleSiteTopology Z) T)).IsLE 0)

lemma isLE_res_VT (T : SmallEtaleSite Z) : ((res i).obj (VT T)).IsLE 0 :=
  isLE_mapDerivedCategory_obj _ _ 0 (isLE_VT T)

theorem bijective_resGabberAffine_iff (F : SmallEtaleAbelianSheaf Z) (q : ℕ) :
    Function.Bijective (GabberAffine.res i F q) ↔
      Function.Bijective (mapHom (res i) (VT (topEtale Z)) (((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧)) :=
  bijective_res_iff _ (GabberAffine.tau i) F q

section BC

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

/-- The shifted comparison of the pullback of a resolution with the resolution of the pullback. -/
abbrev ρq (q : ℤ) : (cxPull g').obj (R.cochainComplex⟦q⟧) ⟶ R'.cochainComplex⟦q⟧ :=
  ((cxPull g').commShiftIso q).hom.app R.cochainComplex ≫ (ψZ (smallEtalePullback g') R R' ψ)⟦q⟧'

lemma bcCx_shift (q : ℤ) : bcCx h (R.cochainComplex⟦q⟧) ≫ (cxPush f').map (ρq R R' ψ q) =
    ((cxPull g).map (((cxPush f).commShiftIso q).hom.app R.cochainComplex) ≫
      ((cxPull g).commShiftIso q).hom.app _) ≫
      (bcCx h R.cochainComplex ≫ (cxPush f').map (ψZ (smallEtalePullback g') R R' ψ))⟦q⟧' ≫
      ((cxPush f').commShiftIso q).inv.app R'.cochainComplex := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  simp [bcCx_f, CochainComplex.shiftFunctor_map_f']
  erw [Category.id_comp, Category.id_comp]

end BC

end Etale

end WeilConjectures.TraceFormula.Proj


