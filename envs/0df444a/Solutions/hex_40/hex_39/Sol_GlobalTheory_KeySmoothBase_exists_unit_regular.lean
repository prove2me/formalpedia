-- Prove2me | solution 1 for GlobalTheory.KeySmoothBase.exists_unit_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:30:17.484079+00:00
-- url     : https://prove2.me/submissions/55e822e0-ce83-4b9d-9808-5d38f1c233b9

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_67.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsUnitThetaKeyRuleSmoothBase
import Theorems.hex_32.hex_82.Thm_GlobalTheory_KeySmoothBase_ValueAt_map_bot
import Theorems.hex_2b.hex_47.Thm_GlobalTheory_KeySmoothBase_valueAt_of_localization
import Theorems.hex_2e.hex_78.Thm_GlobalTheory_KeySmoothBase_ker_algebraMap_atPrime
import Theorems.hex_32.hex_4b.Thm_GlobalTheory_KeySmoothBase_valueAt_maximalIdeal
import Theorems.hex_24.hex_75.Thm_GlobalTheory_KeySmoothBase_exists_unit_normal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeySmoothBase
variable (κ : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ)
variable {κ}
namespace GlobalTheory.KeySmoothBase
theorem _root_.solution (hF : FieldClause κ) (hU : UnitClause κ) (S : Type) [CommRing S] [IsDomain S]
    [IsRegularRing S] [IsIntegrallyClosed S] [CharZero S] (y : KeyIn S) :
    ∃ u : Sˣ, ∀ (K : Type) [Field K] [CharZero K] (f : S →+* K) (x : KeyIn K), KeyPB x y f → (κ K x : K) = f u := by
  obtain ⟨u, hu⟩ := exists_unit_normal hF hU S y
  refine ⟨u, fun K _ _ f x hx => ?_⟩
  haveI := RingHom.ker_isPrime f
  haveI := isRegularRing_iff.mp ‹IsRegularRing S› (RingHom.ker f)
  exact valueAt_of_localization (RingHom.ker f) (fun _ y' hy => valueAt_maximalIdeal hF hU _ _ y' _ rfl
    (hu.map_bot _ (ker_algebraMap_atPrime _) hy)) K f x rfl hx
end GlobalTheory.KeySmoothBase
