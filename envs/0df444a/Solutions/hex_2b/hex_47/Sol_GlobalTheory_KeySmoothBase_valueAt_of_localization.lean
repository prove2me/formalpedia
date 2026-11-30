-- Prove2me | solution 1 for GlobalTheory.KeySmoothBase.valueAt_of_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:03:28.24077+00:00
-- url     : https://prove2.me/submissions/4673a880-84fa-40d8-b12a-61c802f978bf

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
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
variable (κ : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ)
variable {κ}
namespace GlobalTheory.KeySmoothBase
theorem _root_.solution {R : Type} [CommRing R] {y : KeyIn R} {u : R} (p : Ideal R) [p.IsPrime]
    (h : CharZero (Localization.AtPrime p) → ∀ y' : KeyIn (Localization.AtPrime p),
      KeyPB y' y (algebraMap _ _) → ValueAt κ y' (algebraMap _ _ u) (IsLocalRing.maximalIdeal _)) :
    ValueAt κ y u p := by
  intro K _ _ f x hf hx
  have hs : ∀ s : p.primeCompl, IsUnit (f s) := fun s =>
    Ne.isUnit fun h0 => s.2 (show (s : R) ∈ p from hf ▸ h0)
  let g : Localization.AtPrime p →+* K := IsLocalization.lift hs
  have e : g.comp (algebraMap _ _) = f := IsLocalization.lift_comp hs
  obtain ⟨y', hy⟩ := exists_keyPB_ring y (algebraMap R (Localization.AtPrime p))
  have hk : RingHom.ker g = IsLocalRing.maximalIdeal _ := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top g)) ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap, RingHom.comap_ker, e, hf]
  rw [h g.charZero y' hy K g x hk (GlobalTheory.KeyCancel.keyPB_cancel _ _ _ y y' x _ _ hy (e.symm ▸ hx))]
  exact IsLocalization.lift_eq hs u
end GlobalTheory.KeySmoothBase
