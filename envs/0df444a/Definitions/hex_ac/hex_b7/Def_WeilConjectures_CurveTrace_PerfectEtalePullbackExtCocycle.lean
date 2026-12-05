-- Prove2me | Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
-- name    : WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:28:43.273463+00:00
-- url     : https://prove2.me/theorems/acb75ea7-7cd4-5ea5-8748-47b3d14eae2f
-- title:
--   Pulling back cocycles of injective resolutions along an isomorphism
-- statement:
--   For an isomorphism $f:X\to Y$, pullback preserves injectives (local instance); `etalePullbackResolutionCocycle`: a cocycle of the Hom complex into the resolution of $A$ pulls back to a cocycle into the mapped resolution of $f^{*}A$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_36.Def_WeilConjectures_CurveTrace_ExactFunctorCocycle
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pulling back cocycles of injective resolutions along an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open CochainComplex HomComplex WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance pullbackCocyclePreservesInjectives : (smallEtalePullback f).PreservesInjectiveObjects := by
  letI : (smallEtalePullback f).IsEquivalence :=
    Functor.IsEquivalence.mk' (smallEtalePullback (inv f))
      (CohPb.pullbackCompInvIso f).symm (CohPb.pullbackInvCompIso f)
  infer_instance

variable (A : SmallEtaleAbelianSheaf Y) (n : ℕ)
  (x : Cocycle ((singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj
    (const Y (AddCommGrpCat.of (ULift.{1} ℤ)))) (CompactSupportModel.resolution A).cochainComplex n)

/-- The pullback of a cocycle of the global complex along an isomorphism. -/
def etalePullbackResolutionCocycle :
    Cocycle ((singleFunctor (SmallEtaleAbelianSheaf X) 0).obj
      (const X (AddCommGrpCat.of (ULift.{1} ℤ))))
      (exactMappedInjectiveResolution (smallEtalePullback f) (CompactSupportModel.resolution A)).cochainComplex n :=
  (exactMappedResolutionCocycle (smallEtalePullback f) (CompactSupportModel.resolution A) x).precomp
    ((singleFunctor (SmallEtaleAbelianSheaf X) 0).map
      (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv)

end WeilConjectures.CurveTrace


