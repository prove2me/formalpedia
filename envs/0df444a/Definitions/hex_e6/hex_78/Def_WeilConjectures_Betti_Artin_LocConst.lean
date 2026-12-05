-- Prove2me | Definitions.hex_e6.hex_78.Def_WeilConjectures_Betti_Artin_LocConst
-- name    : WeilConjectures_Betti_Artin_LocConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:31.598466+00:00
-- url     : https://prove2.me/theorems/e6782473-8e3b-592a-97ee-cdc4f59119b1
-- title:
--   The constant étale sheaf is the sheaf of locally constant functions
-- statement:
--   Let $X$ be a scheme and $A$ an abelian group.
--   - `LC A`: the abelian sheaf $U\mapsto\{\text{locally constant functions }U\to A\}$ on the small étale site of $X$ (`isSheaf_LCpre`: étale covers are jointly surjective and open).
--   - `constIsoLC`: the constant sheaf $A_X$ is isomorphic to `LC A` (the comparison map is locally injective and locally surjective).
--   - `H0Equiv`: $H^0(X_{\mathrm{et}},A_X)\simeq\{\text{locally constant functions }X\to A\}$, naturally in $A$.
-- source:
--   SGA 4, Exp. VII, §2 (étale sheaf of locally constant functions); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The constant étale sheaf is the sheaf of locally constant functions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace FiniteFields.Betti.Artin

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (A : Ab.{1})

def LCpre : X.Etaleᵒᵖ ⥤ Ab.{1} where
  obj U := AddCommGrpCat.of (LocallyConstant U.unop.left A)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.left.base.hom)
  map_id U := by ext s x; rfl
  map_comp f g := by ext s x; rfl

theorem exists_of_covering {U : X.Etale} (R : Sieve U) (hR : R ∈ Scheme.smallEtaleTopology X U)
    (u : U.left) : ∃ (W : X.Etale) (f : W ⟶ U), R f ∧ ∃ w, f.left w = u := by
  obtain ⟨𝒰, h, hw, le⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hR
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq u
  exact ⟨(𝒰.X i).asOverProp X (hw i), (𝒰.f i).asOverProp X, le _ _ (Presieve.ofArrows.mk i),
    y, hy⟩

theorem exists_pt_pullback {B C U : X.Etale} (f : B ⟶ U) (g : C ⟶ U) (b : B.left) (c : C.left)
    (h : f.left b = g.left c) :
    ∃ z : (pullback f g).left, (pullback.fst f g).left z = b ∧ (pullback.snd f g).left z = c := by
  let e := PreservesPullback.iso (WeilConjectures.Etale.etaleToScheme X) f g
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := g.left) b c h
  have h1 : e.inv ≫ (WeilConjectures.Etale.etaleToScheme X).map (pullback.fst f g) =
      pullback.fst _ _ := PreservesPullback.iso_inv_fst _ _ _
  have h2 : e.inv ≫ (WeilConjectures.Etale.etaleToScheme X).map (pullback.snd f g) =
      pullback.snd _ _ := PreservesPullback.iso_inv_snd _ _ _
  refine ⟨e.inv z, ?_, ?_⟩
  · change (e.inv ≫ (WeilConjectures.Etale.etaleToScheme X).map (pullback.fst f g)) z = b
    rw [h1]
    exact hz₁
  · change (e.inv ≫ (WeilConjectures.Etale.etaleToScheme X).map (pullback.snd f g)) z = c
    rw [h2]
    exact hz₂

section Sheaf

variable {A}

abbrev toLC {W : X.Etale} (s : (LCpre A ⋙ forget AddCommGrpCat).obj (op W)) :
    LocallyConstant W.left A := s

theorem toLC_map {W W' : X.Etale} (g : W' ⟶ W) (s : (LCpre A ⋙ forget AddCommGrpCat).obj (op W))
    (w : W'.left) : toLC ((LCpre A ⋙ forget AddCommGrpCat).map g.op s) w = toLC s (g.left w) := rfl

variable {V : X.Etale} {R : Sieve V} (hR : R ∈ Scheme.smallEtaleTopology X V)
  {x : Presieve.FamilyOfElements (LCpre A ⋙ forget AddCommGrpCat) R.arrows}

theorem eq_of_lifts (hx : x.Compatible) {W₁ W₂ : X.Etale} {f₁ : W₁ ⟶ V} {f₂ : W₂ ⟶ V}
    (h₁ : R f₁) (h₂ : R f₂) {w₁ : W₁.left} {w₂ : W₂.left} (hw : f₁.left w₁ = f₂.left w₂) :
    toLC (x f₁ h₁) w₁ = toLC (x f₂ h₂) w₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_pt_pullback f₁ f₂ w₁ w₂ hw
  have := hx (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) h₁ h₂ pullback.condition
  have h := congrArg (fun s ↦ toLC s z) this
  simp only [toLC_map, hz₁, hz₂] at h
  exact h

include hR in

def glue (x : Presieve.FamilyOfElements (LCpre A ⋙ forget AddCommGrpCat) R.arrows) (v : V.left) :
    A :=
  let h := exists_of_covering R hR v
  toLC (x h.choose_spec.choose h.choose_spec.choose_spec.1) h.choose_spec.choose_spec.2.choose

theorem glue_eq (hx : x.Compatible) {W : X.Etale} {f : W ⟶ V} (hf : R f) (w : W.left) :
    glue hR x (f.left w) = toLC (x f hf) w := by
  let h := exists_of_covering R hR (f.left w)
  exact eq_of_lifts hx _ _ h.choose_spec.choose_spec.2.choose_spec

theorem isLocallyConstant_glue (hx : x.Compatible) : IsLocallyConstant (glue hR x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro v
  obtain ⟨W, f, hf, w, rfl⟩ := exists_of_covering R hR v
  set W' := {w' : W.left | toLC (x f hf) w' = toLC (x f hf) w}
  have hW' : IsOpen W' := (toLC (x f hf)).isLocallyConstant.isOpen_fiber _
  refine ⟨f.left.base '' W', f.left.isOpenMap _ hW', ⟨w, rfl, rfl⟩, ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  rw [glue_eq hR hx hf, glue_eq hR hx hf]
  exact hw'

end Sheaf

theorem isSheaf_LCpre : Presheaf.IsSheaf (Scheme.smallEtaleTopology X) (LCpre A) := by
  refine (Presheaf.isSheaf_iff_isSheaf_forget _ (LCpre A) (forget AddCommGrpCat)).mpr
    ((isSheaf_iff_isSheaf_of_type _ _).mpr fun V R hR ↦ ?_)
  intro x hx
  let t : LocallyConstant V.left A := ⟨glue hR x, isLocallyConstant_glue hR hx⟩
  refine ⟨t, fun W f hf ↦ ?_, fun t' ht' ↦ ?_⟩
  · apply LocallyConstant.ext
    intro w
    exact glue_eq hR hx hf w
  · apply LocallyConstant.ext
    intro v
    obtain ⟨W, f, hf, w, rfl⟩ := exists_of_covering R hR v
    have := congrArg (fun s ↦ toLC s w) (ht' f hf)
    simp only [toLC_map] at this
    change toLC t' (f.left w) = glue hR x (f.left w)
    rw [this, glue_eq hR hx hf]

def LC : FiniteFields.Etale.SmallEtaleAbelianSheaf X := ⟨LCpre A, isSheaf_LCpre A⟩

def psiLC : (Functor.const X.Etaleᵒᵖ).obj A ⟶ LCpre A where
  app U := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom)
  naturality U V f := by ext a; rfl

def openObj {U : X.Etale} (W : U.left.Opens) : X.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)

def openHom {U : X.Etale} (W : U.left.Opens) : openObj W ⟶ U :=
  MorphismProperty.Over.homMk W.ι rfl trivial

instance psiLC_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (psiLC (X := X) A) where
  equalizerSieve_mem {U} a b h := by
    by_cases hU : Nonempty U.unop.left
    · obtain ⟨u⟩ := hU
      have hab : a = b := congrArg (fun f : LocallyConstant U.unop.left A ↦ f u) h
      subst hab
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact (Scheme.smallEtaleTopology X).top_mem _
    · refine WeilConjectures.Etale.mem_smallEtaleTopology_of_jointly_surjective _
        (ι := Empty) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) ?_
      rw [Set.iUnion_of_empty]
      exact (Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hU)).symm

instance psiLC_isLocallySurjective :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (psiLC (X := X) A) where
  imageSieve_mem {U} t := by
    let tt : LocallyConstant U.left A := t
    let W : A → U.left.Opens := fun a ↦ ⟨tt ⁻¹' {a}, tt.isLocallyConstant.isOpen_fiber a⟩
    refine WeilConjectures.Etale.mem_smallEtaleTopology_of_jointly_surjective _
      (fun a ↦ openObj (W a)) (fun a ↦ openHom (W a)) (fun a ↦ ⟨a, ?_⟩) ?_
    · apply LocallyConstant.ext
      rintro ⟨u, hu⟩
      exact hu.symm
    · refine Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨tt u, ?_⟩
      change u ∈ Set.range (W (tt u)).ι
      rw [Scheme.Opens.range_ι]
      rfl

def phiLC : WeilConjectures.Etale.const X A ⟶ LC A :=
  ObjectProperty.homMk (sheafifyLift (Scheme.smallEtaleTopology X) (psiLC A) (isSheaf_LCpre A))

theorem toSheafify_phiLC :
    toSheafify (Scheme.smallEtaleTopology X) ((Functor.const X.Etaleᵒᵖ).obj A) ≫ (phiLC A).hom =
      psiLC A :=
  toSheafify_sheafifyLift _ _ _

instance phiLC_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (phiLC (X := X) A).hom := by
  have h := Presheaf.isLocallySurjective_toSheafify' (Scheme.smallEtaleTopology X)
    ((Functor.const X.Etaleᵒᵖ).obj A)
  exact @Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (psiLC A) (toSheafify_phiLC A) (psiLC_isLocallyInjective A) h

instance phiLC_isLocallySurjective :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (phiLC (X := X) A).hom :=
  ⟨fun {U} t ↦ by
    refine GrothendieckTopology.superset_covering _ ?_
      ((psiLC_isLocallySurjective (X := X) A).imageSieve_mem t)
    rintro V g ⟨a, ha⟩
    refine ⟨(toSheafify (Scheme.smallEtaleTopology X)
      ((Functor.const X.Etaleᵒᵖ).obj A)).app (op V) a, ?_⟩
    have e1 := congr_arg (fun f ↦ f.app (op V) a) (toSheafify_phiLC (X := X) A)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e1
    exact e1.trans ha⟩

instance phiLC_isIso : IsIso (phiLC (X := X) A) :=
  (Sheaf.isLocallyBijective_iff_isIso (phiLC A)).mp ⟨inferInstance, inferInstance⟩

def constIsoLC : WeilConjectures.Etale.const X A ≅ LC A := asIso (phiLC A)

variable (X) in

def H0Equiv : FiniteFields.Etale.SmallEtaleCohomology X (WeilConjectures.Etale.const X A) 0 ≃+
    LocallyConstant X A :=
  (Sheaf.H.equiv₀ _ (WeilConjectures.Etale.termIsTerminal X)).trans
    (((sheafToPresheaf _ _).mapIso (constIsoLC (X := X) A)).app
      (op (WeilConjectures.Etale.termObj X))).addCommGroupIsoToAddEquiv

variable {A} {B : Ab.{1}} (h : A ⟶ B)

def LCmap : LC (X := X) A ⟶ LC B :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom h.hom)
      naturality U V f := by ext s; rfl }

theorem constMap_phiLC :
    (constantSheaf (Scheme.smallEtaleTopology X) Ab.{1}).map h ≫ phiLC B = phiLC A ≫ LCmap h := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (LC B).property
  have key : toSheafify (Scheme.smallEtaleTopology X) ((Functor.const X.Etaleᵒᵖ).obj A) ≫
      ((constantSheaf (Scheme.smallEtaleTopology X) Ab.{1}).map h).hom =
      (Functor.const X.Etaleᵒᵖ).map h ≫
        toSheafify (Scheme.smallEtaleTopology X) ((Functor.const X.Etaleᵒᵖ).obj B) :=
    (toSheafify_naturality _ _).symm
  have e1 : (Functor.const X.Etaleᵒᵖ).map h ≫ psiLC B = psiLC A ≫ (LCmap h).hom := by
    ext U a
    rfl
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  erw [← Category.assoc, key, Category.assoc, toSheafify_phiLC, ← Category.assoc,
    toSheafify_phiLC]
  exact e1

variable (X) in
theorem H0Equiv_naturality
    (x : FiniteFields.Etale.SmallEtaleCohomology X (WeilConjectures.Etale.const X A) 0) :
    H0Equiv X B (Sheaf.H.map ((constantSheaf (Scheme.smallEtaleTopology X) Ab.{1}).map h) 0 x) =
      (H0Equiv X A x).map h := by
  simp only [H0Equiv, AddEquiv.trans_apply]
  rw [← Sheaf.H.equiv₀_naturality]
  change ((constantSheaf (Scheme.smallEtaleTopology X) Ab.{1}).map h ≫ phiLC B).hom.app _ _ =
    (phiLC A ≫ LCmap h).hom.app _ _
  rw [constMap_phiLC]

end FiniteFields.Betti.Artin


