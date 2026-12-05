-- Prove2me | solution 1 for WeilConjectures.Etale.openExchange_degreeZero_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T19:37:09.415662+00:00
-- url     : https://prove2.me/submissions/1a76e1ea-9c79-4645-ac5b-36a21ae970d9

import Mathlib
import Theorems.hex_93.hex_67.Thm_WeilConjectures_Etale_openExchange_degreeZero_core_of_read
import Theorems.hex_c3.hex_fd.Thm_WeilConjectures_Etale_concentratedRead

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openExchange_degreeZero_core`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.sq10dShriekLimits

section Abstrait

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

end Abstrait

set_option backward.isDefEq.respectTransparency.types false in

/-- The open–proper exchange in degree zero, core identity -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p] (hpP : LocallyProjective K p)
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) (ν : ℕ) :
    let E' := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let Λ := (CurveTr.Dsh ℓ U).obj ν
    let F := (shriek (i ≫ t)).obj Λ
    (derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app Λ) ≫
      (lerayOpenExchangeNatIso t r p hpP k H i (constantLevelComplex ℓ U)
        (constantLevelComplex_isLevel ℓ U)).inv.app ν ≫
      (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ) ≫ (sq10Exchange i t r p k H).app Λ) =
    (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj F) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app F := by
  exact openExchange_degreeZero_core_of_read ℓ i t r p hpP k H ν (WeilConjectures.Etale.concentratedRead ℓ i r k ν)

end WeilConjectures.Etale
end

end
