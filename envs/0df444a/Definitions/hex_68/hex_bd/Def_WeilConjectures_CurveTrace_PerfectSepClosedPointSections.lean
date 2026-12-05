-- Prove2me | Definitions.hex_68.hex_bd.Def_WeilConjectures_CurveTrace_PerfectSepClosedPointSections
-- name    : WeilConjectures_CurveTrace_PerfectSepClosedPointSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:25.840657+00:00
-- url     : https://prove2.me/theorems/68bdcec8-59dd-528b-ae14-2dbe679926a4
-- title:
--   Sections over a separably closed field are stalks
-- statement:
--   For $K$ separably closed: `selfPoint K`: the identity geometric point of $\operatorname{Spec}K$; `pointElement`: its lift to the final object; `pointSection`: every étale neighbourhood has a section through the point; `restriction`, `presheafIso`: the stalk of a presheaf is its value on $\operatorname{Spec}K$, naturally.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.2 (tag 03QU): étale cohomology of $\operatorname{Spec}K$ is Galois cohomology of the absolute Galois group, p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections over a separably closed field are stalks -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.PointSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsSepClosed K]
/-- The identity geometric point of the spectrum of a separably closed field. -/
abbrev selfPoint := Scheme.pointSmallEtale (𝟙 (Spec (.of K)))
/-- The point of the final étale object over the identity point. -/
abbrev pointElement := topPt (s := 𝟙 (Spec (.of K)))

/-- The section of an étale neighbourhood given by its point. -/
def pointSection {V : (Spec (.of K)).Etale} (x : (selfPoint K).fiber.obj V) :
    topEtale (Spec (.of K)) ⟶ V :=
  MorphismProperty.Over.homMk x.left (Over.w x) trivial

theorem pointSection_map {V W : (Spec (.of K)).Etale} (f : V ⟶ W)
    (x : (selfPoint K).fiber.obj V) :
    pointSection K ((selfPoint K).fiber.map f x) = pointSection K x ≫ f := by
  apply MorphismProperty.Over.Hom.ext
  rfl

theorem pointSection_top : pointSection K (pointElement K) = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  rfl

theorem pointElement_map_section {V : (Spec (.of K)).Etale} (x : (selfPoint K).fiber.obj V) :
    (selfPoint K).fiber.map (pointSection K x) (pointElement K) = x := by
  apply Over.OverMorphism.ext
  exact Category.id_comp _

variable (P : (Spec (.of K)).Etaleᵒᵖ ⥤ Ab.{1})

/-- Restriction from the stalk to the value on the final object. -/
def restriction : (selfPoint K).presheafFiber.obj P ⟶ P.obj (op (topEtale (Spec (.of K)))) :=
  (selfPoint K).presheafFiberDesc (fun _ x => P.map (pointSection K x).op) (by
    intro V W f x
    rw [← Functor.map_comp]
    apply congrArg P.map
    change (pointSection K x ≫ f).op = (pointSection K ((selfPoint K).fiber.map f x)).op
    rw [pointSection_map])

@[reassoc] theorem germ_restriction (V : (Spec (.of K)).Etale) (x : (selfPoint K).fiber.obj V) :
    (selfPoint K).toPresheafFiber V x P ≫ restriction K P = P.map (pointSection K x).op :=
  (selfPoint K).toPresheafFiber_presheafFiberDesc _ _ _ _

/-- The value on the final object is the stalk. -/
def presheafIso : P.obj (op (topEtale (Spec (.of K)))) ≅ (selfPoint K).presheafFiber.obj P where
  hom := (selfPoint K).toPresheafFiber _ (pointElement K) P
  inv := restriction K P
  hom_inv_id := by
    rw [germ_restriction, pointSection_top, op_id]
    exact P.map_id _
  inv_hom_id := by
    apply (selfPoint K).presheafFiber_hom_ext
    intro V x
    rw [← Category.assoc, germ_restriction, (selfPoint K).toPresheafFiber_w,
      pointElement_map_section, Category.comp_id]

variable {P} {Q : (Spec (.of K)).Etaleᵒᵖ ⥤ Ab.{1}} (a : P ⟶ Q)
theorem presheafIso_naturality :
    a.app (op (topEtale (Spec (.of K)))) ≫ (presheafIso K Q).hom =
      (presheafIso K P).hom ≫ (selfPoint K).presheafFiber.map a :=
  ((selfPoint K).toPresheafFiber_naturality a _ (pointElement K)).symm
end WeilConjectures.CurveTrace.PointSections


