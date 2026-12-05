-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFirst_isLE_first
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:54.780277+00:00
-- url     : https://prove2.me/submissions/4bdcacaa-8a0d-4ed5-b537-396262affcb6

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_ea.hex_6a.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficients
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFirst_isLE_first`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance a48vShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

private def v_finSingleIso {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (F : SmallEtaleAbelianSheaf U) :
    (lerayShriekAb i r).obj ((Sp _ 0).obj F) ≅
      (Sp (SmallEtaleAbelianSheaf Y) 0).obj ((RfShriek.higher i r (2 * 0)).obj F) :=
  (derivedPush r).mapIso ((exactPlusSingleNatIso (shriek i) 0).app F) ≪≫
    (rightDerivedExactNatIso (smallEtalePushforward r)).app
      ((Sp _ 0).obj ((shriek i).obj F)) ≪≫
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).app ((shriek i).obj F) ≪≫
    (Sp (SmallEtaleAbelianSheaf Y) 0).mapIso ((higherDirectImageZeroIso r).app ((shriek i).obj F)).symm

/-- The compactly supported image of constant levels along a finite model is concentrated in degree zero -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {U M T : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ T) [IsFinite r] (x : ℕ) :
    ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
  DerivedCategory.Plus.TStructure.t.isLE_of_iso (v_finSingleIso i r ((CurveTr.Dsh ℓ U).obj x)).symm 0

end WeilConjectures.Etale
end

end
