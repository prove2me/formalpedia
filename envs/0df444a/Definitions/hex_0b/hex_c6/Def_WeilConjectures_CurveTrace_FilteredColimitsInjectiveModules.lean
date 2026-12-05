-- Prove2me | Definitions.hex_0b.hex_c6.Def_WeilConjectures_CurveTrace_FilteredColimitsInjectiveModules
-- name    : WeilConjectures_CurveTrace_FilteredColimitsInjectiveModules
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:52.279944+00:00
-- url     : https://prove2.me/theorems/0bc60ec4-a8f1-50d8-8a56-9e700b1b54e2
-- title:
--   Filtered colimits of injective modules over a finite ring are injective
-- statement:
--   Let $R$ be a finite ring (not necessarily commutative), $J$ a small filtered category, $F:J\to R\text{-}\mathrm{Mod}$ a diagram and $c$ a colimit cocone with vertex $M$.
--
--   - Any finite family of elements of $M$ comes from a single stage $F(j)$; two finite families at a stage $j$ with the same images in $M$ become equal at some later stage. (These two statements do not use the finiteness of $R$.)
--   - Every $R$-linear map from a finite module (finite as a set) to $M$ factors through some stage $F(j)$.
--   - If every $F(j)$ is an injective $R$-module, then $M$ is injective. The same holds for a filtered diagram indexed by a category in `Type 1` with morphisms in `Type 0`.
--
--   The proof of injectivity uses Baer's criterion: every left ideal of $R$ is finite, so a map from it to $M$ factors through a stage, where it extends to $R$.
--
--   **Formalization Note.** $R$ lives in `Type`, modules in `ModuleCat.{1} R`, $J$ in `Type 1`. The preservation of the colimit by the forgetful functor is a local instance, not exported.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 56.4 (tag 0AVF), p. 139, for Baer's criterion used in the proof. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Filtered colimits of injective modules over a finite ring are injective -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteRingColimits

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [Ring R] [Finite R]
variable {J : Type 1} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ ModuleCat.{1} R) {c : Cocone F} (hc : IsColimit c)

include hc

local instance forget_preserves_colimit : PreservesColimit F (forget (ModuleCat.{1} R)) :=
  preservesColimit_of_preserves_colimit_cocone
    (ModuleCat.FilteredColimits.colimitCoconeIsColimit F)
    (Types.TypeMax.colimitCoconeIsColimit.{1, 0, 1} (F ⋙ forget (ModuleCat.{1} R)))

omit [Finite R] in

theorem lift_finite_family {I : Type*} [Finite I] (x : I → c.pt) :
    ∃ (j : J) (y : I → F.obj j), ∀ i, c.ι.app j (y i) = x i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have ht := isColimitOfPreserves (forget (ModuleCat.{1} R)) hc
  choose j y hy using fun i => Types.jointly_surjective_of_isColimit ht (x i)
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let a (i : I) : j i ⟶ k := (hk (Finset.mem_image_of_mem j (Finset.mem_univ i))).some
  refine ⟨k, fun i => F.map (a i) (y i), fun i => ?_⟩
  exact (congrArg (fun f : F.obj (j i) ⟶ c.pt => f (y i)) (c.w (a i))).trans (hy i)

omit [Finite R] in

theorem lift_finite_equalities {I : Type*} [Finite I] (j : J)
    (x y : I → F.obj j) (h : ∀ i, c.ι.app j (x i) = c.ι.app j (y i)) :
    ∃ (k : J) (a : j ⟶ k), ∀ i, F.map a (x i) = F.map a (y i) := by
  have ht := isColimitOfPreserves (forget (ModuleCat.{1} R)) hc
  have he (i : I) : ∃ (k : J) (a : j ⟶ k), F.map a (x i) = F.map a (y i) :=
    (Types.FilteredColimit.isColimit_eq_iff' ht (x i) (y i)).1 (h i)
  choose k a ha using he
  obtain ⟨l, b, d, hd⟩ := IsFiltered.wideSpan a
  refine ⟨l, b, fun i => ?_⟩
  rw [← hd i, F.map_comp]
  exact congrArg (F.map (d i)) (ha i)

theorem finite_factor (M : ModuleCat.{1} R) [Finite M] (f : M ⟶ c.pt) :
    ∃ (j : J) (g : M ⟶ F.obj j), g ≫ c.ι.app j = f := by
  obtain ⟨j, v, hv⟩ := lift_finite_family F hc (fun x : M => f x)
  let I := (M × M) ⊕ (R × M)
  let : Finite I := by dsimp [I]; infer_instance
  let left : I → F.obj j := Sum.elim (fun p => v (p.1 + p.2)) (fun p => v (p.1 • p.2))
  let right : I → F.obj j := Sum.elim (fun p => v p.1 + v p.2) (fun p => p.1 • v p.2)
  have he (i : I) : c.ι.app j (left i) = c.ι.app j (right i) := by
    rcases i with ⟨x, y⟩ | ⟨r, x⟩
    · change c.ι.app j (v (x + y)) = c.ι.app j (v x + v y)
      rw [map_add, hv, hv, hv, map_add]
    · change c.ι.app j (v (r • x)) = c.ι.app j (r • v x)
      rw [map_smul, hv, hv, map_smul]
  obtain ⟨k, a, ha⟩ := lift_finite_equalities F hc j left right he
  let g : M ⟶ F.obj k := ModuleCat.ofHom
    { toFun x := F.map a (v x)
      map_add' x y := by
        simpa only [left, right, Sum.elim_inl, map_add] using ha (Sum.inl (x, y))
      map_smul' r x := by
        simpa only [left, right, Sum.elim_inr, map_smul, RingHom.id_apply] using
          ha (Sum.inr (r, x)) }
  refine ⟨k, g, ?_⟩
  ext x
  exact (congrArg (fun b : F.obj j ⟶ c.pt => b (v x)) (c.w a)).trans (hv x)

theorem injective_colimit [∀ j, Module.Injective R (F.obj j)] :
    Module.Injective R c.pt := by
  apply Module.Baer.injective
  intro I h
  let M := ModuleCat.of R (ULift.{1} I)
  let g : M ⟶ c.pt := ModuleCat.ofHom (h.comp ULift.moduleEquiv.toLinearMap)
  obtain ⟨j, g', hg'⟩ := finite_factor F hc M g
  let h' : I →ₗ[R] F.obj j := g'.hom.comp ULift.moduleEquiv.symm.toLinearMap
  obtain ⟨l, hl⟩ := Module.Injective.extension_property R (F.obj j) I R
    I.subtype Subtype.val_injective h'
  refine ⟨(c.ι.app j).hom.comp l, fun x hx => ?_⟩
  change c.ι.app j (l x) = h ⟨x, hx⟩
  rw [show l x = h' ⟨x, hx⟩ from DFunLike.congr_fun hl ⟨x, hx⟩]
  exact congrArg (fun b : M ⟶ c.pt => b (ULift.up ⟨x, hx⟩)) hg'

omit hc in

theorem injective_colimit_small_homs
    {I : Type 1} [Category.{0} I] [IsFiltered I]
    (D : I ⥤ ModuleCat.{1} R) (s : Cocone D) (hs : IsColimit s)
    [∀ i, Module.Injective R (D.obj i)] : Module.Injective R s.pt := by
  let e : AsSmall.{1} I ≌ I := AsSmall.equiv.symm
  let : IsFiltered (AsSmall.{1} I) := IsFiltered.of_equivalence e.symm
  let (j : AsSmall.{1} I) : Module.Injective R ((e.functor ⋙ D).obj j) :=
    inferInstanceAs (Module.Injective R (D.obj (e.functor.obj j)))
  exact injective_colimit (e.functor ⋙ D) (hs.whiskerEquivalence e)

end WeilConjectures.CurveTrace.FiniteRingColimits


