-- Prove2me | solution 1 for GlobalTheory.KeySmoothBase.exists_unit_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:05.997109+00:00
-- url     : https://prove2.me/submissions/fce12a21-5a42-4f42-ab75-d29ca049d437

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
import Theorems.hex_8d.hex_6f.Thm_GlobalTheory_KeySmoothBase_det_ne_zero_of_normalAt
import Theorems.hex_40.hex_39.Thm_GlobalTheory_KeySmoothBase_exists_unit_regular
import Theorems.hex_de.hex_87.Thm_GlobalTheory_KeyPow_value_at_normalForm
import Theorems.hex_96.hex_56.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_atPrime_of_smooth
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_isRegularRing_of_smooth
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.KeySmoothBase
theorem _root_.solution : ThetaUnifAV → Out.PolBaseChangeSt → ∀ N : ℕ → ℕ, KeyRule N 1 charHalf → ∀ (k S : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S] [Algebra.Smooth k S] (y : KeyIn S), ∃ κ : Sˣ, ∀ (s : S →+* ℂ) (x : KeyIn ℂ) (t : ℂ), KeyPB x y s → (∃ (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ), charHalf _ a b ∧ c ≠ 0 ∧ NormalAt x τ M a b c ∧ t = M.det ^ 4 / c ^ 8) → t ^ N y.P.g = s κ := by
  rintro - - N ⟨κ, hH, hF, hU, hN⟩ k S _ _ _ _ _ _ y
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  haveI : IsRegularRing S := GlobalTheory.isRegularRing_of_smooth k S
  haveI : IsIntegrallyClosed S := IsIntegrallyClosed.of_localization_maximal fun p _ hp =>
    (GlobalTheory.isDomain_and_isIntegrallyClosed_atPrime_of_smooth k p (Localization.AtPrime p)).2
  obtain ⟨u, hu⟩ := exists_unit_regular (κ := κ) (fun K K' _ _ _ _ f x x' => hF K K' f x x' x.g_pos)
    (fun R K _ _ _ _ _ _ _ x xK => hU R K x xK x.g_pos) S y
  refine ⟨u, ?_⟩
  rintro s x t hx ⟨τ, M, a, b, c, hab, hc, hn, rfl⟩
  have hg : x.P.g = y.P.g := by
    obtain ⟨_, _, _, hg, -⟩ := hx
    exact hg
  rw [← hu ℂ s x hx, ← hg]
  exact (value_at_normalForm N 1 (κ ℂ) x.P.g a b x.g_pos (hH ℂ)
    (fun y h τ' hy => hN y τ' _ _ y.g_pos ⟨fun i => hab.1 _, fun i => hab.2 _⟩ hy) x rfl τ M c hc
    (det_ne_zero_of_normalAt hn) hn).symm
end GlobalTheory.KeySmoothBase
