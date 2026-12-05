-- Prove2me | Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:29.101776+00:00
-- url     : https://prove2.me/theorems/205a7776-0b9c-5ed4-abbe-d596051d54e7
-- title:
--   Equivariant Hom from a finite set commutes with exact functors
-- statement:
--   For a finite group $G$ acting on a finite set (given by generators and relations), the object of equivariant maps into an object $A$ with $G$-action is a kernel of a map between finite products. An exact functor $F$ preserving these limits commutes with this construction (`comparisonIso`, natural in $A$: `comparisonNatIso`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

/-! # Equivariant Hom from a finite set commutes with exact functors -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (A : Action C G)

theorem relation_comparison :
    F.map (relationMap σ A) ≫ piComparison F (fun _ : Relations G M => A.V) =
      piComparison F (fun _ : M => A.V) ≫ relationMap σ ((F.mapAction G).obj A) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, piComparison_comp_π, ← Functor.map_comp]
  simp only [relationMap, Pi.lift_π]
  cases i with
  | none => simp [relation, Category.assoc, Functor.mapAction]
  | some i =>
    cases i with
    | inl ab => simp [relation, Functor.map_sub, Preadditive.comp_sub, Category.assoc, Functor.mapAction]
    | inr ga => simp [relation, Functor.map_sub, Preadditive.comp_sub, Functor.map_comp,
        Functor.mapAction, Category.assoc]

def comparisonIso : F.obj ((functor σ).obj A) ≅ (functor σ).obj ((F.mapAction G).obj A) :=
  PreservesKernel.iso F (relationMap σ A) ≪≫
    kernel.mapIso _ _ (asIso (piComparison F (fun _ : M => A.V)))
      (asIso (piComparison F (fun _ : Relations G M => A.V))) (relation_comparison σ F A)

@[reassoc (attr := simp)] theorem comparisonIso_ι :
    (comparisonIso σ F A).hom ≫ kernel.ι (relationMap σ ((F.mapAction G).obj A)) =
      F.map (kernel.ι (relationMap σ A)) ≫ piComparison F (fun _ : M => A.V) := by
  simp [comparisonIso, Category.assoc]

@[reassoc] theorem comparisonIso_π (i : M) :
    (comparisonIso σ F A).hom ≫ kernel.ι (relationMap σ ((F.mapAction G).obj A)) ≫
      Pi.π (fun _ : M => F.obj A.V) i =
        F.map (kernel.ι (relationMap σ A) ≫ Pi.π (fun _ : M => A.V) i) := by
  rw [comparisonIso_ι_assoc, piComparison_comp_π, ← F.map_comp]

@[reassoc] theorem comparison_naturality {A B : Action C G} (f : A ⟶ B) :
    F.map ((functor σ).map f) ≫ (comparisonIso σ F B).hom =
      (comparisonIso σ F A).hom ≫ (functor σ).map ((F.mapAction G).map f) := by
  apply (cancel_mono (kernel.ι (relationMap σ ((F.mapAction G).obj B)))).1
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, map_ι_π]
  change F.map ((functor σ).map f) ≫ (comparisonIso σ F B).hom ≫
      kernel.ι (relationMap σ ((F.mapAction G).obj B)) ≫ Pi.π (fun _ : M => F.obj B.V) i =
    (comparisonIso σ F A).hom ≫ kernel.ι (relationMap σ ((F.mapAction G).obj A)) ≫
      Pi.π (fun _ : M => F.obj A.V) i ≫ F.map f.hom
  rw [comparisonIso_π, comparisonIso_π_assoc]
  rw [← F.map_comp, map_ι_π, F.map_comp]

def comparisonNatIso : functor σ ⋙ F ≅ F.mapAction G ⋙ functor σ :=
  NatIso.ofComponents (comparisonIso σ F) (fun f => comparison_naturality σ F f)

end WeilConjectures.CurveTrace.FiniteHom


