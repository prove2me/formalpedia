-- Prove2me | Definitions.hex_65.hex_8f.Def_WeilConjectures_Etale_StrictHenselizationLimit
-- name    : WeilConjectures_Etale_StrictHenselizationLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:29:15.285886+00:00
-- url     : https://prove2.me/theorems/658f60b4-e561-5211-b4fa-b2ac08b975a3
-- title:
--   The spectrum of the strict henselization as a limit of affine étale neighbourhoods
-- statement:
--   - For a diagram $D$ of affine schemes, a colimit cocone of the diagram of rings of global functions gives, by $\operatorname{Spec}$, a limit cone of $D$ in schemes.
--   - Let $s$ be a geometric point of a scheme $S$ (the spectrum of a separably closed field). The affine étale neighbourhoods of $s$ form a cofiltered full subcategory of all étale neighbourhoods, and its inclusion is initial: every étale neighbourhood receives a morphism from an affine one.
--   - The diagram of affine étale neighbourhoods consists of affine schemes with affine transition maps. The strict henselization $\mathcal O^{\mathrm{sh}}_{S,s}$ is also the colimit of global functions over affine neighbourhoods.
--   - Hence $\operatorname{Spec}\mathcal O^{\mathrm{sh}}_{S,s}=\varprojlim V$, the limit over affine étale neighbourhoods $V$ of $s$, in the category of schemes.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 33.3 (tag 04HY), p. 46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The spectrum of the strict henselization as a limit of affine étale neighbourhoods -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section General

variable {I : Type*} [Category I] (D : I ⥤ Scheme.{u}) [∀ i, IsAffine (D.obj i)]

/-- The natural transformation from a diagram of schemes to the spectrum of its global functions. -/
abbrev toSpecΓNat : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
  D.whiskerLeft ΓSpec.adjunction.unit

instance isIso_toSpecΓNat : IsIso (toSpecΓNat D) := by
  have (i : I) : IsIso ((toSpecΓNat D).app i) := IsAffine.affine
  exact NatIso.isIso_of_isIso_app _

/-- The cone over a diagram of affine schemes obtained by applying `Spec` to a cocone of the diagram of global functions. -/
def specCone (c : Cocone (D.op ⋙ Scheme.Γ)) : Cone D :=
  (Cone.postcompose (inv (toSpecΓNat D))).obj
    (Scheme.Spec.mapCone (coneRightOpOfCocone c))

lemma specCone_π_app (c : Cocone (D.op ⋙ Scheme.Γ)) (i : I) :
    (specCone D c).π.app i = Spec.map (c.ι.app (op i)) ≫ inv ((toSpecΓNat D).app i) := by
  simp [specCone]

/-- For a diagram of affine schemes, the spectrum of a colimit of the rings of global functions is a limit of the diagram. -/
def isLimitSpecCone {c : Cocone (D.op ⋙ Scheme.Γ)} (hc : IsColimit c) :
    IsLimit (specCone D c) :=
  (IsLimit.postcomposeHomEquiv (asIso (inv (toSpecΓNat D))) _).symm
    (isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ hc))

end General

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- The property of an étale neighbourhood of a geometric point of being an affine scheme. -/
def affineNbhd : ObjectProperty (Nbhd s) := fun V ↦ IsAffine V.1.left

/-- The category of affine étale neighbourhoods of a geometric point. -/
abbrev ANbhd : Type (u + 1) := (affineNbhd s).FullSubcategory

lemma exists_affine_hom (V : Nbhd s) : ∃ W : ANbhd s, Nonempty (W.1 ⟶ V) := by
  obtain ⟨R, g, _, ψ, h, ⟨b⟩⟩ := exists_specNbhd s V
  exact ⟨⟨specNbhd s R g ψ h, (inferInstance : IsAffine (Spec R))⟩, ⟨b⟩⟩

instance ANbhd.instIsCofiltered : IsCofiltered (ANbhd s) :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful (affineNbhd s).ι
    (fun V ↦ (exists_affine_hom s V).imp fun _ h ↦ h)

instance affineNbhd_ι_initial : (affineNbhd s).ι.Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _
    (fun V ↦ (exists_affine_hom s V).imp fun _ h ↦ h)

/-- The diagram of schemes underlying the affine étale neighbourhoods of a geometric point. -/
def nbhdDiagram : ANbhd s ⥤ Scheme.{u} where
  obj V := V.1.1.left
  map a := a.hom.1.left
  map_id _ := rfl
  map_comp _ _ := rfl

instance isAffine_nbhdDiagram_obj (V : ANbhd s) : IsAffine ((nbhdDiagram s).obj V) := V.2

instance isAffineHom_nbhdDiagram_map {V W : ANbhd s} (a : V ⟶ W) : IsAffineHom ((nbhdDiagram s).map a) :=
  isAffineHom_of_isAffine _

/-- The cocone, with apex the strict henselization, over the rings of global functions of the affine étale neighbourhoods. -/
abbrev coconeA : Cocone ((nbhdDiagram s).op ⋙ Scheme.Γ) :=
  (colimit.cocone (shDiagram s)).whisker (affineNbhd s).ι.op

/-- The strict henselization is the colimit of the rings of global functions of the affine étale neighbourhoods. -/
def isColimitA : IsColimit (coconeA s) :=
  (Functor.Final.isColimitWhiskerEquiv (affineNbhd s).ι.op _).symm (colimit.isColimit _)

/-- The cone, with apex the spectrum of the strict henselization, over the affine étale neighbourhoods. -/
abbrev shCone : Cone (nbhdDiagram s) := specCone (nbhdDiagram s) (coconeA s)

/-- The spectrum of the strict henselization is the limit of the affine étale neighbourhoods of the geometric point. -/
def isLimitShCone : IsLimit (shCone s) := isLimitSpecCone _ (isColimitA s)

end WeilConjectures.Etale


