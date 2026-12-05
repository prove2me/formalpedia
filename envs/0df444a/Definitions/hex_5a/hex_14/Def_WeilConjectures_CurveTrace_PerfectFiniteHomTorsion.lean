-- Prove2me | Definitions.hex_5a.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteHomTorsion
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomTorsion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:24.248963+00:00
-- url     : https://prove2.me/theorems/5a14446f-dced-592a-9da7-7d9b015b9e6e
-- title:
--   Torsion groups with action as group-ring modules
-- statement:
--   `moduleActionFunctor n G`: $\mathbb Z/n[G]$-modules to abelian groups with $G$-action, additive (instance); `torsionActionIso`: an $n$-torsion group with action is recovered from its module; `torsionHomEquiv`: equivariant homomorphisms from $P$ into it are linear maps into its module.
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
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion groups with action as group-ring modules -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) (G : Type) [Monoid G]

/-- Group-ring modules as abelian groups with `G`-action. -/
def moduleActionFunctor : ModuleCat.{1} (MonoidAlgebra (ZMod n) G) ⥤ Action Ab.{1} G where
  obj := moduleActionObject n G
  map f :=
    { hom := AddCommGrpCat.ofHom f.hom.toAddMonoidHom
      comm g := by
        apply AddCommGrpCat.ext
        intro x
        exact f.hom.map_smul (MonoidAlgebra.single g 1) x }
  map_id N := by apply Action.hom_ext; apply AddCommGrpCat.ext; intro x; rfl
  map_comp f g := by apply Action.hom_ext; apply AddCommGrpCat.ext; intro x; rfl

/-- The functor from group-ring modules to actions is additive. Registered as an instance. -/
instance instAdditiveModuleCatMonoidAlgebraZModActionAbModuleActionFunctor : (moduleActionFunctor n G).Additive where
  map_add := by intro N P f g; apply Action.hom_ext; apply AddCommGrpCat.ext; intro x; rfl

variable (B : Ab.{1}) (hB : n • 𝟙 B = 0) (κ : G →* End B)

/-- An `n`-torsion group with action recovered from its group-ring module. -/
def torsionActionIso :
    moduleActionObject n G (TorsionActions.moduleObject n B hB κ) ≅ (⟨B, κ⟩ : Action Ab.{1} G) := by
  letI := TorsionActions.coefficientModule n B hB
  let r := TorsionActions.representation n B hB κ
  refine Action.mkIso (r.asModuleEquiv.toAddEquiv.toAddCommGrpIso) ?_
  intro g
  apply AddCommGrpCat.ext
  intro x
  let y : r.asModule := x
  change r.asModuleEquiv ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) • y) =
    (κ g).hom (r.asModuleEquiv y)
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single]
  simp only [one_smul]
  rfl

variable [Finite G] (P : ModuleCat.{0} (MonoidAlgebra (ZMod n) G)) [Finite P]

/-- Equivariant homomorphisms into a torsion action as group-ring linear maps. -/
def torsionHomEquiv :
    (functor (C := Ab.{1}) (moduleAction n G P)).obj (⟨B, κ⟩ : Action Ab.{1} G) ≃+
      (P →ₗ[MonoidAlgebra (ZMod n) G] TorsionActions.moduleObject n B hB κ) :=
  ((functor (moduleAction n G P)).mapIso (torsionActionIso n G B hB κ).symm).addCommGroupIsoToAddEquiv.trans
    (moduleHomEquiv n G P (TorsionActions.moduleObject n B hB κ))

theorem torsionHomEquiv_apply
    (x : (functor (C := Ab.{1}) (moduleAction n G P)).obj (⟨B, κ⟩ : Action Ab.{1} G)) (p : P) :
    (show B from torsionHomEquiv n G B hB κ P x p) =
      (equiv (moduleAction n G P) (⟨B, κ⟩ : Action Ab.{1} G) x).val p := by
  exact equiv_map (moduleAction n G P) (torsionActionIso n G B hB κ).inv x p

end WeilConjectures.CurveTrace.FiniteHom


