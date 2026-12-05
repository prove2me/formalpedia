-- Prove2me | Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase
-- name    : WeilConjectures_Etale_ProLimitBase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:10:20.75215+00:00
-- url     : https://prove2.me/theorems/37374080-400d-5115-a225-0819a1cd4932
-- title:
--   Base change of a cofiltered system of étale schemes
-- statement:
--   For $f:Y\to S$ and a cofiltered diagram $D:I\to S_{ét}$: `bcSys f D` is the diagram of base changes; `symIso` compares the two descriptions of its underlying schemes; for a limit cone of $D$ with map $t$ to $S$, `bcCone` is the base-changed cone, a limit (`isLimitBcCone`). Affine transition maps, quasi-compactness and quasi-separatedness are preserved (instances).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a cofiltered system of étale schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {S Y : Scheme.{u}} (f : Y ⟶ S) {I : Type u} [SmallCategory I] [IsCofiltered I]
  (D : I ⥤ S.Etale)

/-- The base change of a cofiltered diagram of étale objects. -/
abbrev bcSys : I ⥤ Y.Etale := D ⋙ smallEtaleBaseChange f

lemma Dsch_w {i j : I} (a : i ⟶ j) : (Ed D).map a ≫ (D.obj j).hom = (D.obj i).hom :=
  MorphismProperty.Over.w (D.map a)

/-- The base-changed diagram described by symmetric fibre products. -/
def symIso : pbDiagram f (Ed D) (fun j ↦ (D.obj j).hom) (Dsch_w D) ≅ Ed (bcSys f D) :=
  NatIso.ofComponents (fun j ↦ pullbackSymmetry _ _) (fun {i j} a ↦ by
    have h1 : ((smallEtaleBaseChange f).map (D.map a)).left ≫ pullback.fst (D.obj j).hom f =
        pullback.fst (D.obj i).hom f ≫ (D.map a).left := bc_map_fst _ _
    have h2 : ((smallEtaleBaseChange f).map (D.map a)).left ≫ pullback.snd (D.obj j).hom f =
        pullback.snd (D.obj i).hom f := bc_map_snd _ _
    change (pbDiagram f (Ed D) (fun j ↦ (D.obj j).hom) (Dsch_w D)).map a ≫ (pullbackSymmetry _ _).hom =
      (pullbackSymmetry _ _).hom ≫ ((smallEtaleBaseChange f).map (D.map a)).left
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pbDiagram_map_snd, Category.assoc, h1,
        ← Category.assoc, pullbackSymmetry_hom_comp_fst]
      rfl
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pbDiagram_map_fst, Category.assoc, h2,
        pullbackSymmetry_hom_comp_snd])

variable {cD : Cone (Ed D)} (tc : cD.pt ⟶ S) (htc : ∀ i, cD.π.app i ≫ (D.obj i).hom = tc)

/-- The base change of a limit cone. -/
def bcCone : Cone (Ed (bcSys f D)) :=
  (Cones.postcompose (symIso f D).hom).obj
    (pbCone f (Ed D) (fun j ↦ (D.obj j).hom) (Dsch_w D) tc htc)

lemma bcCone_π_app (i : I) :
    (bcCone f D tc htc).π.app i = pbConeπ f (Ed D) (fun j ↦ (D.obj j).hom) tc htc i ≫
      (pullbackSymmetry _ _).hom := rfl

/-- The base change of a limit cone is a limit cone. -/
def isLimitBcCone (hcD : IsLimit cD) : IsLimit (bcCone f D tc htc) :=
  have : IsConnected I := IsCofiltered.isConnected I
  (IsLimit.postcomposeHomEquiv (symIso f D) _).symm (isLimitPbCone f tc htc hcD)

lemma bcCone_hp (i : I) :
    (bcCone f D tc htc).π.app i ≫ ((bcSys f D).obj i).hom = pullback.fst f tc := by
  rw [bcCone_π_app, Category.assoc]
  change _ ≫ (pullbackSymmetry _ _).hom ≫ pullback.snd (D.obj i).hom f = _
  rw [pullbackSymmetry_hom_comp_snd, pbConeπ_fst]

lemma isPullback_bcSys_map {i j : I} (a : i ⟶ j) :
    IsPullback ((bcSys f D).map a).left (pullback.fst (D.obj i).hom f)
      (pullback.fst (D.obj j).hom f) (D.map a).left := by
  refine IsPullback.of_right (h₁₂ := pullback.snd (D.obj j).hom f) (h₂₂ := (D.obj j).hom)
    (v₁₃ := f) ?_ (bc_map_fst _ _) (IsPullback.of_hasPullback _ _).flip
  have h₂ : ((bcSys f D).map a).left ≫ pullback.snd (D.obj j).hom f =
      pullback.snd (D.obj i).hom f := bc_map_snd _ _
  rw [h₂]
  have h₃ : (D.map a).left ≫ (D.obj j).hom = (D.obj i).hom := Dsch_w D a
  rw [h₃]
  exact (IsPullback.of_hasPullback _ _).flip

/-- Base change preserves affine transition maps. Registered as an instance. -/
instance isAffineHom_bcSys_map [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a).left] {i j : I}
    (a : i ⟶ j) : IsAffineHom ((bcSys f D).map a).left :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_bcSys_map f D a).flip
    (inferInstanceAs (IsAffineHom (D.map a).left))

/-- Base-changed stages are quasi-compact. Registered as an instance. -/
instance compactSpace_bcSys [QuasiCompact f] [∀ i, IsAffine (D.obj i).left] (i : I) :
    CompactSpace ((bcSys f D).obj i).left := by
  have : CompactSpace (D.obj i).left := inferInstance
  have : CompactSpace ((𝟭 Scheme).obj (D.obj i).left) := this
  change CompactSpace ↥(pullback (D.obj i).hom f)
  infer_instance

/-- Base-changed stages are quasi-separated. Registered as an instance. -/
instance quasiSeparatedSpace_bcSys [QuasiSeparated f] [∀ i, IsAffine (D.obj i).left] (i : I) :
    QuasiSeparatedSpace ((bcSys f D).obj i).left := by
  have : QuasiSeparatedSpace (D.obj i).left := inferInstance
  have : QuasiSeparatedSpace ((𝟭 Scheme).obj (D.obj i).left) := this
  change QuasiSeparatedSpace ↥(pullback (D.obj i).hom f)
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.obj i).hom f)

end WeilConjectures.Etale.ProLim


