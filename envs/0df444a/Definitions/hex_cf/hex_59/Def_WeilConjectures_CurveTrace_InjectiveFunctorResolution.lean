-- Prove2me | Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
-- name    : WeilConjectures_CurveTrace_InjectiveFunctorResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:25:19.688332+00:00
-- url     : https://prove2.me/theorems/cf594637-44b5-494b-8f27-0a2744d614de
-- title:
--   An exact functor preserving injective objects sends injective resolutions to injective resolutions
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between abelian categories that preserves finite limits and finite colimits (it is exact) and preserves injective objects, and let $Y\to R^\bullet$ be an injective resolution.
--
--   - $F(Y)\to F(R^\bullet)$ is an injective resolution of $F(Y)$.
--   - Its associated $\mathbb Z$-indexed complex is isomorphic to $F$ applied to the $\mathbb Z$-indexed complex of $R^\bullet$, compatibly with the augmentations from $F(Y)[0]$.
--
--   **Formalization Note.** Mathlib's `InjectiveResolution` is indexed by $\mathbb N$; its $\mathbb Z$-indexed complex is the extension by zero, and the comparison is that of `ExtendFunctor`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An exact functor preserving injective objects sends injective resolutions to injective resolutions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesInjectiveObjects] {Y : C} (R : InjectiveResolution Y)

/-- The injective resolution of `F.obj Y` obtained by applying an exact functor preserving injectives to an injective resolution of `Y`. -/
def exactMappedInjectiveResolution : InjectiveResolution (F.obj Y) where
  cocomplex := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  injective i := by change Injective (F.obj (R.cocomplex.X i)); infer_instance
  ι := (singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app Y ≫
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι

/-- The isomorphism between the cochain complex of the mapped resolution and `F` applied to the cochain complex of `R`. -/
def exactMappedInjectiveResolutionCochainIso :
    (exactMappedInjectiveResolution F R).cochainComplex ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex :=
  (mapExtendIso F R.cocomplex).symm

theorem exactMappedInjectiveResolution_augmentation :
    (exactMappedInjectiveResolution F R).ι' ≫
      (exactMappedInjectiveResolutionCochainIso F R).hom =
    (F.mapCochainComplexSingleFunctor 0).inv.app Y ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map R.ι' := by
  apply HomologicalComplex.from_single_hom_ext
  simp [InjectiveResolution.ι'_f_zero, exactMappedInjectiveResolutionCochainIso,
    exactMappedInjectiveResolution, mapExtendIso, mapExtendComponent,
    InjectiveResolution.cochainComplexXIso, Functor.mapCochainComplexSingleFunctor,
    singleMapHomologicalComplex, singleObjXSelf, singleObjXIsoOfEq,
    CochainComplex.singleFunctor, CochainComplex.singleFunctors]

end WeilConjectures.CurveTrace


