-- Prove2me | Definitions.hex_52.hex_ab.Def_WeilConjectures_CurveTrace_PerfectBaerCycles
-- name    : WeilConjectures_CurveTrace_PerfectBaerCycles
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:25.753175+00:00
-- url     : https://prove2.me/theorems/52ab5205-b2e1-55e4-959e-3d4c2d0351d7
-- title:
--   Baer criterion for the cycles of a complex of injective modules
-- statement:
--   Let $R$ be a ring and $K$ a cochain complex of $R$-modules with $K^q$ injective. If $\operatorname{Hom}_R(R/I,K)$ is exact in degree $q+1$ for every ideal $I$, then every map $R/I\to K^{q+1}$ killed by $d$ lifts to $K^q$, and the cycle module $\ker(d:K^q\to K^{q+1})$ is injective (`injective_cycles_of_hom_exact`), by Baer's criterion.
-- source:
--   Baer's criterion (e.g. Weibel, An Introduction to Homological Algebra, 2.3.1); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Module.Injective
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Baer criterion for the cycles of a complex of injective modules -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type} [Ring R] (K : CochainComplex (ModuleCat.{1} R) ℤ) (q : ℤ)

theorem ideal_lifts_of_hom_exact
    (he : ∀ I : Ideal R,
      (((moduleLinearHom (ModuleCat.of R (R ⧸ I))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).ExactAt (q + 1)) :
    ∀ (I : Ideal R) (f : (R ⧸ I) →ₗ[R] K.X (q + 1)),
      (K.d (q + 1) (q + 2)).hom.comp f = 0 →
        ∃ g : (R ⧸ I) →ₗ[R] K.X q, (K.d q (q + 1)).hom.comp g = f := by
  intro I f hf
  let H := ((moduleLinearHom (ModuleCat.of R (R ⧸ I))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  have hs : (H.sc' q (q + 1) (q + 2)).Exact :=
    (H.exactAt_iff' q (q + 1) (q + 2) (by simp) (by simp; omega)).1 (he I)
  exact (ShortComplex.ab_exact_iff _).1 hs f hf

theorem injective_cycles_of_ideal_lifts [Module.Injective R (K.X q)]
    (hlift : ∀ (I : Ideal R) (f : (R ⧸ I) →ₗ[R] K.X (q + 1)),
      (K.d (q + 1) (q + 2)).hom.comp f = 0 →
        ∃ g : (R ⧸ I) →ₗ[R] K.X q, (K.d q (q + 1)).hom.comp g = f) :
    Module.Injective R (LinearMap.ker (K.d q (q + 1)).hom) := by
  apply Module.Baer.injective
  intro I f
  obtain ⟨g, hg⟩ := Module.Injective.extension_property R (K.X q) I R
    I.subtype Subtype.val_injective ((LinearMap.ker (K.d q (q + 1)).hom).subtype.comp f)
  have hvan : I ≤ LinearMap.ker ((K.d q (q + 1)).hom.comp g) := by
    intro x hx
    change (K.d q (q + 1)).hom (g x) = 0
    rw [show g x = (f ⟨x, hx⟩).val from DFunLike.congr_fun hg ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).property
  let h := I.liftQ ((K.d q (q + 1)).hom.comp g) hvan
  have hh : (K.d (q + 1) (q + 2)).hom.comp h = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    change (K.d (q + 1) (q + 2)).hom ((K.d q (q + 1)).hom (g x)) = 0
    exact congrArg (fun t : K.X q ⟶ K.X (q + 2) => t (g x)) (K.d_comp_d q (q + 1) (q + 2))
  obtain ⟨k, hk⟩ := hlift I h hh
  let e := g - k.comp I.mkQ
  have he (x : R) : e x ∈ LinearMap.ker (K.d q (q + 1)).hom := by
    change (K.d q (q + 1)).hom (g x - k (I.mkQ x)) = 0
    rw [map_sub, show (K.d q (q + 1)).hom (k (I.mkQ x)) =
      (K.d q (q + 1)).hom (g x) from DFunLike.congr_fun hk (I.mkQ x), sub_self]
  refine ⟨e.codRestrict _ he, fun x hx => ?_⟩
  apply Subtype.ext
  change g x - k (I.mkQ x) = (f ⟨x, hx⟩).val
  rw [show I.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero I).2 hx, map_zero, sub_zero]
  exact DFunLike.congr_fun hg ⟨x, hx⟩

theorem injective_cycles_of_hom_exact [Module.Injective R (K.X q)]
    (he : ∀ I : Ideal R,
      (((moduleLinearHom (ModuleCat.of R (R ⧸ I))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).ExactAt (q + 1)) :
    Module.Injective R (LinearMap.ker (K.d q (q + 1)).hom) :=
  injective_cycles_of_ideal_lifts K q (ideal_lifts_of_hom_exact K q he)

end WeilConjectures.CurveTrace


