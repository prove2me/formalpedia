-- Prove2me | Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomModules
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:36.646916+00:00
-- url     : https://prove2.me/theorems/0a2c063d-00ba-5500-b922-54558d39c5de
-- title:
--   Group-ring modules as group actions
-- statement:
--   - `moduleAction n G P`: the action of $G$ on a $\mathbb Z/n[G]$-module $P$ through the basis elements $g$; `moduleActionObject`: a $\mathbb Z/n[G]$-module as an abelian group with $G$-action.
--   - `toLinear`, `fromLinear`, `linearMapsEquiv`: equivariant maps between such actions are the $\mathbb Z/n[G]$-linear maps; `moduleHomEquiv`: the same for the equivariant homomorphism group.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_91.hex_f4.Def_WeilConjectures_CurveTrace_PerfectFiniteHomElements
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Group-ring modules as group actions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) (G : Type) [Monoid G]

/-- The action of `G` on a group-ring module through basis elements. -/
def moduleAction (P : Type*) [AddCommGroup P] [Module (MonoidAlgebra (ZMod n) G) P] :
    G →* AddMonoid.End P where
  toFun g :=
    { toFun p := (MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) • p
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  map_one' := by
    ext p
    change (MonoidAlgebra.single (1 : G) 1 : MonoidAlgebra (ZMod n) G) • p = p
    rw [← MonoidAlgebra.one_def, one_smul]
  map_mul' g h := by
    ext p
    change (MonoidAlgebra.single (g * h) 1 : MonoidAlgebra (ZMod n) G) • p =
      (MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) •
        ((MonoidAlgebra.single h 1 : MonoidAlgebra (ZMod n) G) • p)
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

/-- A group-ring module as an abelian group with `G`-action. -/
def moduleActionObject (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) : Action Ab.{1} G :=
  ⟨AddCommGrpCat.of N,
    { toFun g := AddCommGrpCat.ofHom (moduleAction n G N g)
      map_one' := by
        apply AddCommGrpCat.ext
        intro x
        exact DFunLike.congr_fun (moduleAction n G N).map_one x
      map_mul' g h := by
        apply AddCommGrpCat.ext
        intro x
        exact DFunLike.congr_fun ((moduleAction n G N).map_mul g h) x }⟩

variable [Finite G] (P : ModuleCat.{0} (MonoidAlgebra (ZMod n) G)) [Finite P]
  (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G))

/-- An equivariant map as a group-ring linear map. -/
def toLinear (f : equivariantMaps (moduleAction n G P) (moduleActionObject n G N)) :
    P →ₗ[MonoidAlgebra (ZMod n) G] N := by
  letI : Module (ZMod n) P := Module.compHom P (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G))
  letI : Module (ZMod n) N := Module.compHom N (algebraMap (ZMod n) (MonoidAlgebra (ZMod n) G))
  letI : IsScalarTower (ZMod n) (MonoidAlgebra (ZMod n) G) P :=
    IsScalarTower.of_compHom (ZMod n) (MonoidAlgebra (ZMod n) G) P
  letI : IsScalarTower (ZMod n) (MonoidAlgebra (ZMod n) G) N :=
    IsScalarTower.of_compHom (ZMod n) (MonoidAlgebra (ZMod n) G) N
  let f₀ : P →+ N :=
    { toFun p := f.val p
      map_zero' := f.val.map_zero
      map_add' := f.val.map_add }
  refine { f₀ with map_smul' := ?_ }
  intro a p
  change f₀ (a • p) = a • f₀ p
  induction a using MonoidAlgebra.induction_on with
  | of g => exact f.property g p
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | smul r a ha => simp only [smul_assoc, ZMod.map_smul f₀, ha]

/-- A group-ring linear map as an equivariant map. -/
def fromLinear (f : P →ₗ[MonoidAlgebra (ZMod n) G] N) :
    equivariantMaps (moduleAction n G P) (moduleActionObject n G N) :=
  ⟨f.toAddMonoidHom, fun g p => f.map_smul (MonoidAlgebra.single g 1) p⟩

/-- Equivariant maps identified with group-ring linear maps. -/
def linearMapsEquiv :
    equivariantMaps (moduleAction n G P) (moduleActionObject n G N) ≃+
      (P →ₗ[MonoidAlgebra (ZMod n) G] N) where
  toFun := toLinear n G P N
  invFun := fromLinear n G P N
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext p; rfl

/-- The equivariant homomorphism group identified with group-ring linear maps. -/
def moduleHomEquiv :
    (functor (C := Ab.{1}) (moduleAction n G P)).obj (moduleActionObject n G N) ≃+
      (P →ₗ[MonoidAlgebra (ZMod n) G] N) :=
  (equiv (moduleAction n G P) (moduleActionObject n G N)).trans (linearMapsEquiv n G P N)

end WeilConjectures.CurveTrace.FiniteHom


