-- Prove2me | Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:27:17.060156+00:00
-- url     : https://prove2.me/theorems/f3aff0ab-d0c5-5270-ba1c-771745e6fa85
-- title:
--   Constant inputs of finite Leray diagrams are single objects
-- statement:
--   The complexes $Rr_*i_!\Lambda_\nu$ (and their extension by zero) for a finite $r$ are concentrated in degree $0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_76.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZero

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekFiniteLerayTruncationZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant inputs of finite Leray diagrams are single objects -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- `Rr_* i_! Λ_ν` is the single complex `r_* i_! Λ_ν` for finite `r`. -/
private def finiteShriekSingleIso {U M Y : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (F : SmallEtaleAbelianSheaf U) :
    (lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≅
      (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj
        ((smallEtalePushforward r).obj ((shriek i).obj F)) :=
  (derivedPush r).mapIso ((exactPlusSingleNatIso (shriek i) 0).app F) ≪≫
    (rightDerivedExactNatIso (smallEtalePushforward r)).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek i).obj F)) ≪≫
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).app ((shriek i).obj F)

/-- The same after extension by zero along `k`. -/
private def finiteLerayInputSingleIso {U M Y Q : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (k : Y ⟶ Q) [IsOpenImmersion k] (F : SmallEtaleAbelianSheaf U) :
    (pullPlus (shriek k)).obj
      ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
    (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Q) 0).obj
      ((shriek k).obj ((smallEtalePushforward r).obj ((shriek i).obj F))) :=
  (pullPlus (shriek k)).mapIso (finiteShriekSingleIso i r F) ≪≫
    (exactPlusSingleNatIso (shriek k) 0).app
      ((smallEtalePushforward r).obj ((shriek i).obj F))

local instance finiteShriek_isLE {U M Y : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (F : SmallEtaleAbelianSheaf U) :
    ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)).IsLE 0 :=
  DerivedCategory.Plus.TStructure.t.isLE_of_iso (finiteShriekSingleIso i r F).symm 0
local instance finiteShriek_isGE {U M Y : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (F : SmallEtaleAbelianSheaf U) :
    ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)).IsGE 0 :=
  DerivedCategory.Plus.TStructure.t.isGE_of_iso (finiteShriekSingleIso i r F).symm 0
local instance finiteLerayInput_isLE {U M Y Q : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (k : Y ⟶ Q) [IsOpenImmersion k] (F : SmallEtaleAbelianSheaf U) :
    ((pullPlus (shriek k)).obj
      ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))).IsLE 0 :=
  DerivedCategory.Plus.TStructure.t.isLE_of_iso (finiteLerayInputSingleIso i r k F).symm 0
local instance finiteLerayInput_isGE {U M Y Q : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (k : Y ⟶ Q) [IsOpenImmersion k] (F : SmallEtaleAbelianSheaf U) :
    ((pullPlus (shriek k)).obj
      ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))).IsGE 0 :=
  DerivedCategory.Plus.TStructure.t.isGE_of_iso (finiteLerayInputSingleIso i r k F).symm 0

local instance constantFiniteShriek_isGE (ℓ : ℕ) [Fact ℓ.Prime]
    {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] :
    ∀ ν : ℕ, ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r).obj ν).IsGE 0 :=
  fun ν => finiteShriek_isGE i r ((CurveTr.Dsh ℓ U).obj ν)

end WeilConjectures.PoincareDuality.TraceFK


