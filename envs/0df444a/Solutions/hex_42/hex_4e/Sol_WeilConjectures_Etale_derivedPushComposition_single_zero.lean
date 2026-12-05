-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushComposition_single_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:47.255153+00:00
-- url     : https://prove2.me/submissions/408dc9f1-fafa-446c-9d87-3362c09bd48a

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_95.hex_b7.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_hom_eq
import Theorems.hex_aa.hex_57.Thm_WeilConjectures_Etale_ZNa_derivedComposition_zero_read

attribute [local instance] WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushComposition_single_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance znk_preservesInjective {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforward f).PreservesInjectiveObjects :=
  ⟨fun {_} _ ↦ WeilConjectures.TraceFormula.Proj.injective_pushforward f _⟩

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of the derived composition of a finite pushforward and an arbitrary pushforward -/
theorem _root_.solution {X Y S : Scheme.{0}} (b : X ⟶ Y) [IsFinite b] (q : Y ⟶ S)
    (F : SmallEtaleAbelianSheaf X) :
    (DerivedCategory.Plus.homologyFunctor _ ((0 : ℕ) : ℤ)).map
        ((derivedPushCompositionNatIso b q).hom.app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
          (derivedPush q).map
            ((rightDerivedExactNatIso (smallEtalePushforward b)).hom.app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
              (exactPlusSingleNatIso (smallEtalePushforward b) 0).hom.app F)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward q) 0).hom.app ((smallEtalePushforward b).obj F) ≫
      (smallEtalePushforward q).rightDerivedZeroIsoSelf.hom.app ((smallEtalePushforward b).obj F) =
    (rightDerivedPlusReadNatIso (smallEtalePushforward (b ≫ q)) 0).hom.app F ≫
      (smallEtalePushforward (b ≫ q)).rightDerivedZeroIsoSelf.hom.app F ≫
      (smallEtalePushforwardComp b q).inv.app F := by
  rw [DerivedPushCocycle.derivedPushCompositionNatIso_hom_eq]
  simp only [NatTrans.comp_app, Category.assoc]
  exact ZNa.derivedComposition_zero_read (smallEtalePushforward b) (smallEtalePushforward q)
    (smallEtalePushforwardComp b q) F

end WeilConjectures.Etale
end

end
