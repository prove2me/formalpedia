-- Prove2me | Definitions.hex_91.hex_f4.Def_WeilConjectures_CurveTrace_PerfectFiniteHomElements
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomElements
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:29.92996+00:00
-- url     : https://prove2.me/theorems/91f4f52c-cf8f-5afe-97a9-039f501d5ad9
-- title:
--   Elements of the finite equivariant Hom object of abelian groups
-- statement:
--   For abelian groups, the kernel object describing equivariant maps (see `CurveTrace_PerfectFiniteHomComparison`) is isomorphic to the group of $G$-equivariant additive maps $M\to A$ (`equiv`), compatibly with maps of $G$-modules.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elements of the finite equivariant Hom object of abelian groups -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (I : Type) [Finite I] (B : Ab.{1})

theorem product_lift_eval (f : I → B) (i : I) :
    (Pi.π (fun _ : I => B) i).hom
      ((Pi.lift (fun j : I => AddCommGrpCat.ofHom
        (Pi.evalAddMonoidHom (fun _ : I => B) j))).hom f) = f i :=
  congrArg (fun k : AddCommGrpCat.of (I → B) ⟶ B => k.hom f)
    (Pi.lift_π (fun j : I => AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : I => B) j)) i)

def coordinates : ((∏ᶜ fun _ : I => B) : Ab.{1}) ≃+ (I → B) where
  toFun z i := (Pi.π (fun _ : I => B) i).hom z
  invFun f := (Pi.lift (fun i : I => AddCommGrpCat.ofHom
    (Pi.evalAddMonoidHom (fun _ : I => B) i))) f
  left_inv z := by
    apply Concrete.limit_ext (Discrete.functor (fun _ : I => B))
    rintro ⟨i⟩
    exact product_lift_eval I B _ i
  right_inv f := by funext i; exact product_lift_eval I B f i
  map_add' x y := by funext i; simp

@[simp] theorem coordinates_symm_eval (f : I → B) (i : I) :
    (Pi.π (fun _ : I => B) i).hom ((coordinates I B).symm f) = f i :=
  product_lift_eval I B f i

variable {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action Ab.{1} G)

def equivariantMaps : AddSubgroup (M →+ A.V) where
  carrier := {f | ∀ g m, f (σ g m) = (A.ρ g).hom (f m)}
  zero_mem' := by intro g m; simp
  add_mem' hf hh := by intro g m; simp [hf g m, hh g m]
  neg_mem' hf := by intro g m; simp [hf g m]

theorem kernel_equation (x : (functor (C := Ab.{1}) σ).obj A) (i : Relations G M) :
    (relation σ A i).hom ((kernel.ι (relationMap σ A)).hom x) = 0 := by
  have hπ : relationMap σ A ≫ Pi.π (fun _ : Relations G M => A.V) i = relation σ A i :=
    Pi.lift_π _ _
  have hz : kernel.ι (relationMap σ A) ≫ relation σ A i = 0 := by
    rw [← hπ, ← Category.assoc, kernel.condition, zero_comp]
  exact congrArg (fun f => f.hom x) hz

def toEquivariant (x : (functor (C := Ab.{1}) σ).obj A) : equivariantMaps σ A := by
  let z := (kernel.ι (relationMap σ A)).hom x
  let f : M →+ A.V :=
    { toFun m := coordinates M A.V z m
      map_zero' := kernel_equation σ A x none
      map_add' a b := by
        have h := kernel_equation σ A x (some (.inl (a, b)))
        change (coordinates M A.V z (a + b) - coordinates M A.V z a) -
          coordinates M A.V z b = 0 at h
        simpa [add_comm] using (sub_eq_iff_eq_add).1 (sub_eq_zero.mp h) }
  refine ⟨f, fun g m => ?_⟩
  exact sub_eq_zero.mp (kernel_equation σ A x (some (.inr (g, m))))

def fromEquivariant (f : equivariantMaps σ A) : (functor (C := Ab.{1}) σ).obj A :=
  (AddCommGrpCat.kernelIsoKer (relationMap σ A)).inv
    ⟨(coordinates M A.V).symm f.val, by
      apply Concrete.limit_ext (Discrete.functor (fun _ : Relations G M => A.V))
      rintro ⟨i⟩
      change (Pi.π (fun _ : Relations G M => A.V) i).hom
        ((relationMap σ A).hom ((coordinates M A.V).symm f.val)) = _
      have hπ : (relationMap σ A) ≫ Pi.π (fun _ : Relations G M => A.V) i = relation σ A i :=
        Pi.lift_π _ _
      have h := congrArg (fun k => k.hom ((coordinates M A.V).symm f.val)) hπ
      rw [show (Pi.π (fun _ : Relations G M => A.V) i).hom
          ((relationMap σ A).hom ((coordinates M A.V).symm f.val)) =
          (relation σ A i).hom ((coordinates M A.V).symm f.val) from h]
      change (relation σ A i).hom ((coordinates M A.V).symm f.val) =
        (Pi.π (fun _ : Relations G M => A.V) i).hom 0
      simp only [map_zero]
      cases i with
      | none => simp [relation]
      | some i =>
        cases i with
        | inl ab => simp [relation, f.val.map_add]
        | inr ga => simp [relation, f.property ga.1 ga.2]⟩

theorem fromEquivariant_ι (f : equivariantMaps σ A) :
    (kernel.ι (relationMap σ A)).hom (fromEquivariant σ A f) =
      (coordinates M A.V).symm f.val := by
  unfold fromEquivariant
  change ((AddCommGrpCat.kernelIsoKer (relationMap σ A)).inv ≫
    kernel.ι (relationMap σ A)).hom _ = _
  rw [AddCommGrpCat.kernelIsoKer_inv_comp_ι]
  rfl

theorem to_from (f : equivariantMaps σ A) :
    toEquivariant σ A (fromEquivariant σ A f) = f := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro m
  change coordinates M A.V ((kernel.ι (relationMap σ A)).hom (fromEquivariant σ A f)) m = f.val m
  rw [fromEquivariant_ι]
  exact congrFun ((coordinates M A.V).apply_symm_apply f.val) m

theorem from_to (x : (functor (C := Ab.{1}) σ).obj A) :
    fromEquivariant σ A (toEquivariant σ A x) = x := by
  apply (AddCommGrpCat.mono_iff_injective (kernel.ι (relationMap σ A))).1 inferInstance
  rw [fromEquivariant_ι]
  apply (coordinates M A.V).injective
  rw [AddEquiv.apply_symm_apply]
  rfl

def equiv : (functor (C := Ab.{1}) σ).obj A ≃+ equivariantMaps σ A where
  toFun := toEquivariant σ A
  invFun := fromEquivariant σ A
  left_inv := from_to σ A
  right_inv := to_from σ A
  map_add' x y := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro m
    change (Pi.π (fun _ : M => A.V) m).hom ((kernel.ι (relationMap σ A)).hom (x + y)) =
      (Pi.π (fun _ : M => A.V) m).hom ((kernel.ι (relationMap σ A)).hom x) +
        (Pi.π (fun _ : M => A.V) m).hom ((kernel.ι (relationMap σ A)).hom y)
    simp

theorem equiv_map {A B : Action Ab.{1} G} (f : A ⟶ B)
    (x : (functor (C := Ab.{1}) σ).obj A) (m : M) :
    (equiv σ B ((functor σ).map f x)).val m = f.hom.hom ((equiv σ A x).val m) := by
  exact congrArg (fun k : (functor (C := Ab.{1}) σ).obj A ⟶ B.V => k.hom x)
    (show ((functor σ).map f ≫ kernel.ι (relationMap σ B)) ≫ Pi.π (fun _ : M => B.V) m =
      (kernel.ι (relationMap σ A) ≫ Pi.π (fun _ : M => A.V) m) ≫ f.hom by
      simp [functor, powerFunctor, Category.assoc])

end WeilConjectures.CurveTrace.FiniteHom


