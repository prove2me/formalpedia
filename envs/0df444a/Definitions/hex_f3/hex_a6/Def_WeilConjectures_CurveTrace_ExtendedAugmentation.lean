-- Prove2me | Definitions.hex_f3.hex_a6.Def_WeilConjectures_CurveTrace_ExtendedAugmentation
-- name    : WeilConjectures_CurveTrace_ExtendedAugmentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:25:06.505804+00:00
-- url     : https://prove2.me/theorems/f3a6626a-c082-5f8d-9f66-4a0979ed8190
-- title:
--   Augmentations of complexes extended from $\mathbb N$ to $\mathbb Z$, and their image under a functor
-- statement:
--   Let $\mathcal C,\mathcal D$ be abelian categories, $K$ a cochain complex indexed by $\mathbb N$ and $s:A[0]\to K$ a map from $A$ placed in degree $0$.
--
--   - The extended augmentation $A[0]\to\tilde K$ into the extension by zero of $K$ to $\mathbb Z$.
--   - For an additive functor $T$, the augmentation $T(A)[0]\to T(K)$ obtained by applying $T$ to $s$.
--   - These are compatible: the extended augmentation of $T(s)$, followed by the comparison $\widetilde{T(K)}\cong T(\tilde K)$, equals the canonical isomorphism $T(A)[0]\cong T(A[0])$ followed by $T$ applied to the extended augmentation of $s$.
--
--   The compatibility statement carries the hypotheses that $T$ preserves finite limits and finite colimits (section variables), which it does not use.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Augmentations of complexes extended from $\mathbb N$ to $\mathbb Z$, and their image under a functor -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {A : C} {K : CochainComplex C ℕ} (s : (CochainComplex.single₀ C).obj A ⟶ K)

/-- The map from `A` placed in degree `0` to the extension by zero of `K`, induced by an augmentation `s`. -/
def extendedAugmentation : (CochainComplex.singleFunctor C 0).obj A ⟶ K.extend ComplexShape.embeddingUpNat :=
  (extendSingleIso ComplexShape.embeddingUpNat A 0 (0 : ℤ) rfl).inv ≫
    extendMap s ComplexShape.embeddingUpNat

/-- The augmentation of `T` applied to `K`, obtained by applying `T` to `s`. -/
def mappedAugmentationNat : (CochainComplex.single₀ D).obj (T.obj A) ⟶
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj K :=
  (singleMapHomologicalComplex T (ComplexShape.up ℕ) 0).inv.app A ≫
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).map s

theorem extendedAugmentation_map_square :
    extendedAugmentation (mappedAugmentationNat T s) ≫ (mapExtendIso T K).inv =
      (T.mapCochainComplexSingleFunctor 0).inv.app A ≫
        (T.mapHomologicalComplex (ComplexShape.up ℤ)).map (extendedAugmentation s) := by
  apply HomologicalComplex.from_single_hom_ext
  simp [extendedAugmentation, mappedAugmentationNat, mapExtendIso, mapExtendComponent,
    extendMap_f, extendSingleIso_inv_f, Functor.mapCochainComplexSingleFunctor,
    singleMapHomologicalComplex, singleObjXSelf, singleObjXIsoOfEq,
    CochainComplex.singleFunctor, CochainComplex.singleFunctors]

end WeilConjectures.CurveTrace


