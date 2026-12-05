-- Prove2me | Definitions.hex_56.hex_94.Def_WeilConjectures_CurveTrace_PerfectParallelNativeClosedCurveAugmentationFactors
-- name    : WeilConjectures_CurveTrace_PerfectParallelNativeClosedCurveAugmentationFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:08.406767+00:00
-- url     : https://prove2.me/theorems/56944d59-0195-5123-a4f7-a3e663c3a04d
-- title:
--   An additive functor applied to an extended augmentation of a resolution
-- statement:
--   Let $T$ be an additive functor between abelian categories and $s:A[0]\to K$ an augmentation of a cochain complex indexed by $\mathbb N$. Applying $T$ to the augmentation extended to $\mathbb Z$-indexed complexes gives, through the isomorphisms $T(A[0])\cong T(A)[0]$ and $\mathrm{mapExtendIso}$, the extended augmentation of $T(s)$. No exactness of $T$ is assumed.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_f3.hex_a6.Def_WeilConjectures_CurveTrace_ExtendedAugmentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An additive functor applied to an extended augmentation of a resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (T : C ⥤ D) [T.Additive] {A : C} {K : CochainComplex C ℕ}
  (s : (CochainComplex.single₀ C).obj A ⟶ K)

theorem additiveAugmentation_extend_square :
    (singleMapHomologicalComplex T (ComplexShape.up ℤ) 0).inv.app A ≫
        (T.mapHomologicalComplex (ComplexShape.up ℤ)).map (extendedAugmentation s) ≫
        (mapExtendIso T K).hom =
      extendedAugmentation (mappedAugmentationNat T s) := by
  apply HomologicalComplex.from_single_hom_ext
  simp [extendedAugmentation, mappedAugmentationNat, mapExtendIso, mapExtendComponent,
    extendMap_f, extendSingleIso_inv_f, singleMapHomologicalComplex,
    singleObjXSelf, singleObjXIsoOfEq, CochainComplex.singleFunctor,
    CochainComplex.singleFunctors]

end WeilConjectures.CurveTrace


