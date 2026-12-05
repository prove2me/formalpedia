-- Prove2me | Definitions.hex_6a.hex_5b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkSplit
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkSplit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:07.642819+00:00
-- url     : https://prove2.me/theorems/6a5bb39e-ed31-50f7-8644-a457f3fdacc2
-- title:
--   The stalk of the Godement unit is split
-- statement:
--   `fibreUnitRetraction X x F`: the projection from the stalk at $x$ of the Godement step to the stalk of $F$, a natural retraction of the unit.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of the Godement unit is split -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (x : X)

/-- The retraction of the stalk of the Godement unit at a point. -/
def fibreUnitRetraction (F : SmallEtaleAbelianSheaf X) :
    (sf (point X x)).obj ((step X).obj F) ⟶ (sf (point X x)).obj F :=
  (sf (point X x)).map (Pi.π (fun y : X => (component X y).obj F) x) ≫
    (point X x).skyscraperSheafAdjunction.counit.app ((sf (point X x)).obj F)

@[reassoc]
theorem fibreUnitRetraction_unit (F : SmallEtaleAbelianSheaf X) :
    (sf (point X x)).map ((unit X).app F) ≫ fibreUnitRetraction X x F = 𝟙 _ := by
  let S := sf (point X x)
  let adj := (point X x).skyscraperSheafAdjunction (A := Ab.{1})
  change S.map ((unit X).app F) ≫
    (S.map (Pi.π (fun y : X => (component X y).obj F) x) ≫ adj.counit.app (S.obj F)) = _
  rw [← Category.assoc, ← S.map_comp]
  have hp : (unit X).app F ≫ Pi.π (fun y : X => (component X y).obj F) x = adj.unit.app F := by
    simp only [unit, Pi.lift_π]
    rfl
  rw [hp]
  exact adj.left_triangle_components F

@[reassoc]
theorem fibreUnitRetraction_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    (sf (point X x)).map ((step X).map f) ≫ fibreUnitRetraction X x H =
      fibreUnitRetraction X x F ≫ (sf (point X x)).map f := by
  let S := sf (point X x)
  let adj := (point X x).skyscraperSheafAdjunction (A := Ab.{1})
  have hp : (step X).map f ≫ Pi.π (fun y : X => (component X y).obj H) x =
      Pi.π (fun y : X => (component X y).obj F) x ≫ (component X x).map f := by
    simp only [step, Pi.lift_π]
  change S.map ((step X).map f) ≫
    S.map (Pi.π (fun y : X => (component X y).obj H) x) ≫ adj.counit.app (S.obj H) =
      (S.map (Pi.π (fun y : X => (component X y).obj F) x) ≫ adj.counit.app (S.obj F)) ≫ S.map f
  rw [← S.map_comp_assoc, hp, S.map_comp]
  simp only [Category.assoc]
  congr 1
  simpa only [component, Functor.comp_map, Functor.id_map] using adj.counit.naturality (S.map f)

end WeilConjectures.CurveTrace.CoefficientComplex


