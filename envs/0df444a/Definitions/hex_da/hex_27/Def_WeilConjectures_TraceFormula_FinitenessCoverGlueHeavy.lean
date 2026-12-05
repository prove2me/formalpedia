-- Prove2me | Definitions.hex_da.hex_27.Def_WeilConjectures_TraceFormula_FinitenessCoverGlueHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessCoverGlueHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:36.491633+00:00
-- url     : https://prove2.me/theorems/da27bd62-0337-57c0-8d86-b6f4bb22b5f2
-- title:
--   Gluing the representing schemes over affine opens
-- statement:
--   Assume $L$ locally framed with values in a finite $M_0$. For each affine open $V$, `RV V` is a relative representing object (`RelRepr`) over $V$, finite étale (instances). The transition maps `trE` are unique, compatible and cartesian (`isPullback_trE`); they form `glueFunctor`, `glueNat` and the relative gluing data `glueData`, whose glued scheme is `EG` with structure map `pG` and charts `ιG` (open immersions).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr
import Definitions.hex_24.hex_69.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr2
import Definitions.hex_7c.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr3
import Definitions.hex_c4.hex_cc.Def_WeilConjectures_TraceFormula_FinitenessCoverRestr
import Theorems.hex_de.hex_0d.Thm_WeilConjectures_TraceFormula_Finiteness_relRepr_of_isAffine
import Definitions.hex_5f.hex_06.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gluing the representing schemes over affine opens -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

/-- A chosen representing object of frames of `L` over the affine open `V`. -/
def RV (V : X.affineOpens) : RelRepr L M₀ (UV V) :=
  (WeilConjectures.TraceFormula.Finiteness.relRepr_of_isAffine L (UV V) (locFramedOver_of_locFramed hL _)).some

/-- The structure map of `RV V` is finite. Registered as an instance. -/
instance instIsFiniteLeftSchemeDiscretePUnitpiRV (V : X.affineOpens) : IsFinite (RV hL V).π.left := (RV hL V).finite

/-- The structure map of `RV V` is étale. Registered as an instance. -/
instance etale_π (V : X.affineOpens) : AlgebraicGeometry.Etale (RV hL V).π.left := by
  have h1 : AlgebraicGeometry.Etale ((RV hL V).π.left ≫ (UV V).hom) := by
    rw [MorphismProperty.Over.w (RV hL V).π]
    exact (RV hL V).P.prop
  exact AlgebraicGeometry.Etale.of_comp _ (UV V).hom

lemma exists_trE {V' V : X.affineOpens} (h : V' ≤ V) :
    ∃ t : (RV hL V').P ⟶ (RV hL V).P, t ≫ (RV hL V).π = (RV hL V').π ≫ ιo h ∧
      frRes (RV hL V).z t = (RV hL V').z :=
  (RV hL V).surj _ _ (RV hL V').frame

/-- The unique transition map between the representing objects over `V' ≤ V`. -/
def trE {V' V : X.affineOpens} (h : V' ≤ V) : (RV hL V').P ⟶ (RV hL V).P :=
  (exists_trE hL h).choose

lemma trE_π {V' V : X.affineOpens} (h : V' ≤ V) :
    trE hL h ≫ (RV hL V).π = (RV hL V').π ≫ ιo h := (exists_trE hL h).choose_spec.1

lemma trE_z {V' V : X.affineOpens} (h : V' ≤ V) :
    frRes (RV hL V).z (trE hL h) = (RV hL V').z := (exists_trE hL h).choose_spec.2

lemma trE_unique {V' V : X.affineOpens} (h : V' ≤ V) (t : (RV hL V').P ⟶ (RV hL V).P)
    (ht : t ≫ (RV hL V).π = (RV hL V').π ≫ ιo h) (hz : frRes (RV hL V).z t = (RV hL V').z) :
    t = trE hL h :=
  (RV hL V).inj _ _ (by rw [ht, trE_π]) (by rw [hz, trE_z])

lemma trE_refl (V : X.affineOpens) : trE hL (le_refl V) = 𝟙 _ :=
  (trE_unique hL _ _ (by rw [ιo_refl, Category.id_comp, Category.comp_id]) (frRes_id _)).symm

lemma trE_trans {V'' V' V : X.affineOpens} (h₁ : V'' ≤ V') (h₂ : V' ≤ V) :
    trE hL (h₁.trans h₂) = trE hL h₁ ≫ trE hL h₂ :=
  (trE_unique hL _ _ (by rw [Category.assoc, trE_π, ← Category.assoc, trE_π, Category.assoc,
    ← ιo_trans]) (by rw [← frRes_frRes, trE_z, trE_z])).symm

lemma isPullback_trE {V' V : X.affineOpens} (h : V' ≤ V) :
    IsPullback (trE hL h).left (RV hL V').π.left (RV hL V).π.left (X.homOfLE (hle h)) := by
  let πV := (RV hL V).π.left
  let Q := pullback πV (X.homOfLE (hle h))
  have : AlgebraicGeometry.Etale (pullback.snd πV (X.homOfLE (hle h))) := inferInstance
  let Qo : X.Etale := Scheme.Etale.mk (pullback.snd πV (X.homOfLE (hle h)) ≫ V'.1.ι ≫ 𝟙 X)
  let fstO : Qo ⟶ (RV hL V).P := MorphismProperty.Over.homMk (pullback.fst _ _) (by
    have e1 := MorphismProperty.Over.w (RV hL V).π
    change pullback.fst πV _ ≫ (RV hL V).P.hom = pullback.snd πV _ ≫ V'.1.ι ≫ 𝟙 X
    rw [← e1]
    erw [pullback.condition_assoc]
    change pullback.snd πV _ ≫ X.homOfLE (hle h) ≫ V.1.ι ≫ 𝟙 X = _
    rw [X.homOfLE_ι_assoc]) trivial
  let sndO : Qo ⟶ UV V' := MorphismProperty.Over.homMk (pullback.snd _ _) rfl trivial
  have hcond : fstO ≫ (RV hL V).π = sndO ≫ ιo h :=
    MorphismProperty.Over.Hom.ext pullback.condition
  let α : (RV hL V').P ⟶ Qo := MorphismProperty.Over.homMk
    (pullback.lift (trE hL h).left (RV hL V').π.left
      (congrArg (fun k ↦ k.left) (trE_π hL h))) (by
      change pullback.lift _ _ _ ≫ pullback.snd πV _ ≫ V'.1.ι ≫ 𝟙 X = _
      rw [pullback.lift_snd_assoc]
      exact MorphismProperty.Over.w (RV hL V').π) trivial
  have hαf : α ≫ fstO = trE hL h := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
  have hαs : α ≫ sndO = (RV hL V').π := MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)
  obtain ⟨β, hβ, hβ'⟩ := (RV hL V').surj sndO (frRes (RV hL V).z fstO)
    ((RV hL V).frame.restrict _)
  have hαβ : α ≫ β = 𝟙 _ := (RV hL V').inj _ _
    (by rw [Category.assoc, hβ, hαs, Category.id_comp])
    (by rw [← frRes_frRes, hβ', frRes_frRes, hαf, trE_z, frRes_id])
  have hβα : β ≫ α = 𝟙 _ := by
    have h1 : (β ≫ α) ≫ sndO = sndO := by rw [Category.assoc, hαs, hβ]
    have h2 : (β ≫ α) ≫ fstO = fstO := by
      rw [Category.assoc, hαf]
      exact (RV hL V).inj _ _
        (by rw [Category.assoc, trE_π, ← Category.assoc, hβ, hcond])
        (by rw [← frRes_frRes, trE_z, hβ'])
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact (congrArg (fun k ↦ k.left) h2).trans (Category.id_comp _).symm
    · exact (congrArg (fun k ↦ k.left) h1).trans (Category.id_comp _).symm
  let i : (RV hL V').P.left ≅ pullback πV (X.homOfLE (hle h)) :=
    { hom := α.left
      inv := β.left
      hom_inv_id := congrArg (fun k ↦ k.left) hαβ
      inv_hom_id := congrArg (fun k ↦ k.left) hβα }
  refine IsPullback.of_iso_pullback ⟨congrArg (fun k ↦ k.left) (trE_π hL h)⟩ i ?_ ?_
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

/-- The diagram of representing schemes over the affine opens of `X`. -/
def glueFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj V := (RV hL V).P.left
  map f := (trE hL (leOfHom f)).left
  map_id V := by
    change (trE hL (le_refl V)).left = 𝟙 _
    rw [trE_refl]
    rfl
  map_comp f g := by
    change (trE hL ((leOfHom f).trans (leOfHom g))).left = _
    rw [trE_trans]
    rfl

/-- The structure maps of the representing schemes, as a natural transformation. -/
def glueNat : glueFunctor hL ⟶ X.directedAffineCover.functorOfLocallyDirected where
  app V := (RV hL V).π.left
  naturality V' V f := by
    change (trE hL (leOfHom f)).left ≫ (RV hL V).π.left =
      (RV hL V').π.left ≫ X.homOfLE (hle (leOfHom f))
    exact congrArg (fun k ↦ k.left) (trE_π hL (leOfHom f))

/-- Relative gluing data for the representing schemes over the directed affine cover. -/
def glueData : X.directedAffineCover.RelativeGluingData where
  functor := glueFunctor hL
  natTrans := glueNat hL
  equifibered _ _ f := isPullback_trE hL (leOfHom f)

/-- The glued representing scheme. -/
abbrev EG : Scheme.{u} := (glueData hL).glued

/-- The structure map of the glued scheme to `X`. -/
abbrev pG : EG hL ⟶ X := (glueData hL).toBase

/-- The chart of the glued scheme over the affine open `V`. -/
abbrev ιG (V : X.affineOpens) : (RV hL V).P.left ⟶ EG hL :=
  colimit.ι (glueData hL).functor V

lemma ιG_pG (V : X.affineOpens) : ιG hL V ≫ pG hL = (RV hL V).π.left ≫ V.1.ι :=
  (glueData hL).ι_toBase V

lemma trE_ιG {V' V : X.affineOpens} (h : V' ≤ V) : (trE hL h).left ≫ ιG hL V = ιG hL V' :=
  colimit.w (glueData hL).functor (homOfLE h)

lemma isPullback_ιG (V : X.affineOpens) :
    IsPullback (ιG hL V) (RV hL V).π.left (pG hL) V.1.ι :=
  ((glueData hL).isPullback_natTrans_ι_toBase V).flip

/-- The charts `ιG V` are open immersions. Registered as an instance. -/
instance instIsOpenImmersioniotaG (V : X.affineOpens) : IsOpenImmersion (ιG hL V) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_ιG hL V).flip
    (inferInstance : IsOpenImmersion V.1.ι)

end WeilConjectures.TraceFormula.Finiteness


