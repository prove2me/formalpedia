-- Prove2me | Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
-- name    : WeilConjectures_PoincareDuality_TraceFKExactSingleNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:50.828169+00:00
-- url     : https://prove2.me/theorems/4879b862-0b85-5646-8a26-d49d6f20a060
-- title:
--   Exact functors commute with single complexes
-- statement:
--   Here `pullPlus F` is the functor induced on bounded-below derived categories by an exact functor $F$. `exactPlusSingleNatIso i`: `pullPlus F` $(G[-i])\cong F(G)[-i]$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors commute with single complexes -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

set_option backward.isDefEq.respectTransparency.types false in

/-- `pullPlus F` of a single complex is the single complex of the image. -/
def exactPlusSingleNatIso (i : ℤ) :
    DerivedCategory.Plus.singleFunctor A i ⋙ pullPlus F ≅
      F ⋙ DerivedCategory.Plus.singleFunctor B i :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pullPlusιIso F) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A i) _ ≪≫
      F.mapDerivedCategorySingleFunctor i ≪≫
      Functor.isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorιIso B i).symm ≪≫
      (Functor.associator _ _ _).symm)

end WeilConjectures.PoincareDuality.TraceFK


