-- Prove2me | Definitions.hex_8c.hex_b0.Def_WeilConjectures_Etale_ProLimitDescendedRefinement
-- name    : WeilConjectures_Etale_ProLimitDescendedRefinement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:39:58.428603+00:00
-- url     : https://prove2.me/theorems/8cb094e3-0054-408a-8614-45357ecf3486
-- title:
--   Composition of descended morphisms and descended objects at the stages of a cofiltered limit of étale schemes
-- statement:
--   In the setting of `ProEtaleLimitKanExtension` (a cofiltered system $E$ in $Y_{\mathrm{et}}$ with affine transition maps and limit $Y_\infty$):
--   - descended morphisms compose (`DescHom.comp`), compatibly with their limits;
--   - the limit of a descended object is the base change from a stage; points lift along cartesian squares; étale objects of a stage stay étale;
--   - a morphism to the stage $V\times_{E_i}E_l$ gives a descended morphism (`descOfStage`), with cartesian square; the stages of an affine object are affine (instance `isAffine_stage`); an étale map to a stage gives an étale object of that stage (`stageEtale`);
--   - an open piece $\iota:W\to V$ of an étale object gives an étale object and a descended morphism (`openPiece`, `openPieceHom`), with cartesian square.
--
--   These are steps toward refining coverings of descended objects by finite families of descended morphisms.
-- source:
--   Auxiliary statement of this formalization (standard étale cohomology (limits of schemes), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_2a.hex_cb.Def_WeilConjectures_Etale_ProEtaleLimitLocalDescent
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composition of descended morphisms and descended objects at the stages of a cofiltered limit of étale schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c)

lemma exists_preimage_of_isPullback {P X X' Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ X'}
    {f : X ⟶ Z} {g : X' ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : X') (hxy : f x = g y) :
    ∃ p : P, fst p = x ∧ snd p = y := by
  obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, h1]
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd, h2]

lemma etale_left {X : Scheme.{u}} {U V : X.Etale} (f : U ⟶ V) : Etale f.left :=
  MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) f.left V.hom V.prop
    (by rw [MorphismProperty.Over.w f]; exact U.prop)

/-- The composite of two descended morphisms. -/
def DescHom.comp {k j m : I} {a : k ⟶ j} {b : m ⟶ k} {V : (E.obj j).left.Etale}
    {V' : (E.obj k).left.Etale} {V'' : (E.obj m).left.Etale}
    (d : DescHom a V' V) (d' : DescHom b V'' V') : DescHom (b ≫ a) V'' V where
  ψ := d'.ψ ≫ d.ψ
  w := by
    rw [Category.assoc, d.w, ← Category.assoc, d'.w, Category.assoc, ← Functor.map_comp]

lemma descLim_comp_left {k j m : I} {a : k ⟶ j} {b : m ⟶ k} {V : (E.obj j).left.Etale}
    {V' : (E.obj k).left.Etale} {V'' : (E.obj m).left.Etale}
    (d : DescHom a V' V) (d' : DescHom b V'' V') :
    (descLim (c := c) (d.comp d')).left = (descLim (c := c) d').left ≫ (descLim (c := c) d).left := by
  apply pullback.hom_ext
  · rw [descLim_left_fst, Category.assoc, descLim_left_fst, ← Category.assoc, descLim_left_fst,
      Category.assoc]
    rfl
  · rw [descLim_left_snd, Category.assoc, descLim_left_snd, descLim_left_snd]

lemma descLim_comp {k j m : I} {a : k ⟶ j} {b : m ⟶ k} {V : (E.obj j).left.Etale}
    {V' : (E.obj k).left.Etale} {V'' : (E.obj m).left.Etale}
    (d : DescHom a V' V) (d' : DescHom b V'' V') :
    descLim (c := c) (d.comp d') = descLim (c := c) d' ≫ descLim (c := c) d :=
  MorphismProperty.Over.Hom.ext (descLim_comp_left d d')

section Square

variable (i : I) (V : (E.obj i).left.Etale) (l : Over i)

lemma isPullback_lim_stage :
    IsPullback (pbConeπ V.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (c := c.whisker (Over.forget i))
        (c.π.app i) (fun j ↦ c.w j.hom) l)
      (pullback.snd V.hom (c.π.app i)) (pullback.snd V.hom ((Ed E).map l.hom)) (c.π.app l.left) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst V.hom ((Ed E).map l.hom)) (h₂₂ := (Ed E).map l.hom)
    (v₁₃ := V.hom) ?_ (pbConeπ_snd _ _ _ _ _ l) (IsPullback.of_hasPullback _ _)
  rw [pbConeπ_fst, c.w l.hom]
  exact IsPullback.of_hasPullback _ _

variable {V' : (E.obj l.left).left.Etale} (g : V'.left ⟶ (stageD i V).obj l)
  (hg : V'.hom = g ≫ pullback.snd V.hom ((Ed E).map l.hom))

/-- The descended morphism given by a morphism to a stage of the system. -/
def descOfStage : DescHom l.hom V' V where
  ψ := g ≫ pullback.fst _ _
  w := by rw [hg, Category.assoc, Category.assoc, pullback.condition]

include hg in

lemma isPullback_descOfStage :
    IsPullback (pullback.fst V'.hom (c.π.app l.left)) (descLim (c := c) (descOfStage i V l g hg)).left g
      (pbConeπ V.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (c := c.whisker (Over.forget i))
        (c.π.app i) (fun j ↦ c.w j.hom) l) := by
  have hsq : pullback.fst V'.hom (c.π.app l.left) ≫ g =
      (descLim (c := c) (descOfStage i V l g hg)).left ≫
        pbConeπ V.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (c := c.whisker (Over.forget i))
          (c.π.app i) (fun j ↦ c.w j.hom) l := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pbConeπ_fst, descLim_left_fst]
      rfl
    · rw [Category.assoc, Category.assoc, pbConeπ_snd]
      refine ((congrArg (pullback.fst V'.hom (c.π.app l.left) ≫ ·) hg.symm).trans
        pullback.condition).trans ?_
      have e : (descLim (c := c) (descOfStage i V l g hg)).left ≫ pullback.snd V.hom (c.π.app i) =
          pullback.snd V'.hom (c.π.app l.left) := descLim_left_snd _
      rw [← Category.assoc, e]
      rfl
  have t := isPullback_lim_stage (c := c) i V l
  have big : IsPullback (pullback.fst V'.hom (c.π.app l.left))
      ((descLim (c := c) (descOfStage i V l g hg)).left ≫ pullback.snd V.hom (c.π.app i))
      (g ≫ pullback.snd V.hom ((Ed E).map l.hom)) (c.π.app l.left) := by
    have e : (descLim (c := c) (descOfStage i V l g hg)).left ≫ pullback.snd V.hom (c.π.app i) =
        pullback.snd V'.hom (c.π.app l.left) := descLim_left_snd _
    rw [e, ← hg]
    exact IsPullback.of_hasPullback _ _
  exact IsPullback.of_bot big hsq t

end Square

section Local

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]

/-- The stages `V ×_{E i} E l` of an affine étale object are affine. -/
instance isAffine_stage (i : I) (V : (E.obj i).left.Etale) [IsAffine V.left] (l : Over i) :
    IsAffine ((stageD i V).obj l) := by
  have hA : IsAffineHom ((Ed E).map l.hom) := inferInstanceAs (IsAffineHom (E.map l.hom).left)
  have : IsAffine ((𝟭 Scheme).obj V.left) := ‹IsAffine V.left›
  change IsAffine (pullback V.hom ((Ed E).map l.hom))
  have : IsAffineHom (pullback.fst V.hom ((Ed E).map l.hom)) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ hA
  exact isAffine_of_isAffineHom (pullback.fst V.hom ((Ed E).map l.hom))

/-- An étale map to a stage, as an étale object over that stage. -/
abbrev stageEtale (i : I) (V : (E.obj i).left.Etale) (l : Over i) {V'' : Scheme.{u}}
    (g : V'' ⟶ (stageD i V).obj l) [Etale g] : (E.obj l.left).left.Etale :=
  @Scheme.Etale.mk _ _ (g ≫ pullback.snd V.hom ((Ed E).map l.hom))
    (MorphismProperty.comp_mem (@Etale) _ _ (inferInstanceAs (Etale g))
      (MorphismProperty.pullback_snd (P := @Etale) _ _ V.prop))

section OpenPiece

variable (i : I) (V : (E.obj i).left.Etale) {R : CommRingCat.{u}} (ι : Spec R ⟶ V.left)
  [IsOpenImmersion ι]

/-- An open piece of an étale object, as an étale object. -/
abbrev openPiece : (E.obj i).left.Etale :=
  @Scheme.Etale.mk _ _ (ι ≫ V.hom) (MorphismProperty.comp_mem (@Etale) _ _ inferInstance V.prop)

/-- The descended morphism from an open piece to the object. -/
def openPieceHom : DescHom (𝟙 i) (openPiece i V ι) V where
  ψ := ι
  w := by
    rw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm

lemma isPullback_openPiece :
    IsPullback (pullback.fst (openPiece i V ι).hom (c.π.app i))
      (descLim (c := c) (openPieceHom i V ι)).left ι (pullback.fst V.hom (c.π.app i)) := by
  have e : (descLim (c := c) (openPieceHom i V ι)).left ≫ pullback.snd V.hom (c.π.app i) =
      pullback.snd (openPiece i V ι).hom (c.π.app i) := descLim_left_snd _
  refine IsPullback.of_bot (v₂₁ := pullback.snd V.hom (c.π.app i)) (v₂₂ := V.hom)
    (h₃₁ := c.π.app i) ?_ (descLim_left_fst (c := c) (openPieceHom i V ι)).symm
    (IsPullback.of_hasPullback _ _)
  rw [e]
  exact IsPullback.of_hasPullback _ _

end OpenPiece

variable [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

end Local

end WeilConjectures.Etale.ProLim


