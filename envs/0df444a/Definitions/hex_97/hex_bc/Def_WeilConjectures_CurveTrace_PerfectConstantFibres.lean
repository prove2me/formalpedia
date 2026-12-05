-- Prove2me | Definitions.hex_97.hex_bc.Def_WeilConjectures_CurveTrace_PerfectConstantFibres
-- name    : WeilConjectures_CurveTrace_PerfectConstantFibres
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:43.134599+00:00
-- url     : https://prove2.me/theorems/97bc1f90-5cb2-591a-99cb-515fd2d2ba9d
-- title:
--   The fibre of a constant sheaf at a point of a site is its value
-- statement:
--   Let $\Phi$ be a point of a site $(\mathcal C,J)$ and $A$ an abelian group. `presheafIso`: the fibre at $\Phi$ of the constant presheaf with value $A$ is $A$ (the colimit of a constant diagram over the connected category of elements); `sheafIso`: the same for the constant sheaf, through the comparison of fibres of a presheaf and of its sheafification. The germ maps are computed.
-- source:
--   Auxiliary material of this formalization (sheaf theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The fibre of a constant sheaf at a point of a site is its value -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.CurveTrace.ConstantFibres

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  (Φ : GrothendieckTopology.Point.{0} J) (A : Ab.{1})

/-- The fibre at a point of the constant presheaf with value `A` is `A`. -/
def presheafIso : Φ.presheafFiber.obj ((Functor.const Cᵒᵖ).obj A) ≅ A := by
  change colimit ((Functor.const Φ.fiber.Elementsᵒᵖ).obj A) ≅ A
  exact (colimit.isColimit _).coconePointUniqueUpToIso
    (isColimitConstCocone Φ.fiber.Elementsᵒᵖ A)

@[reassoc (attr := simp)] theorem germ_presheafIso (V : C) (x : Φ.fiber.obj V) :
    Φ.toPresheafFiber V x ((Functor.const Cᵒᵖ).obj A) ≫ (presheafIso Φ A).hom = 𝟙 A :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimitConstCocone Φ.fiber.Elementsᵒᵖ A) (op ⟨V, x⟩)

/-- The fibre at a point of the constant sheaf with value `A` is `A`. -/
def sheafIso : Φ.sheafFiber.obj ((constantSheaf J Ab.{1}).obj A) ≅ A :=
  (Φ.presheafToSheafCompSheafFiberIso Ab.{1}).app ((Functor.const Cᵒᵖ).obj A) ≪≫
    presheafIso Φ A

end WeilConjectures.CurveTrace.ConstantFibres


