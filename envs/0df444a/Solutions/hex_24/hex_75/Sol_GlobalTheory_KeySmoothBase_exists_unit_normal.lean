-- Prove2me | solution 1 for GlobalTheory.KeySmoothBase.exists_unit_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:03:26.773497+00:00
-- url     : https://prove2.me/submissions/44de22de-5d8b-46ee-8240-8dec3002fb74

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
import Theorems.hex_08.hex_00.Thm_GlobalTheory_KeySmoothBase_valueAt_bot
import Theorems.hex_55.hex_bd.Thm_GlobalTheory_KeySmoothBase_exists_unit_dvr
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
theorem _root_.solution (hF : FieldClause κ) (hU : UnitClause κ) (S : Type) [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [IsIntegrallyClosed S] [CharZero S] (y : KeyIn S) : ∃ u : Sˣ, ValueAt κ y u ⊥ := by
  let K := FractionRing S
  obtain ⟨xK, hK⟩ := exists_keyPB_ring y (algebraMap S K)
  obtain ⟨h₁, h₂, -⟩ := _root_.P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed.{0, 0, 0} S K
  have key : ∀ (p : Ideal S) [p.IsPrime], p.height = 1 →
      (κ K xK : K) ∈ primeLocalSubalgebra K p ∧ ((κ K xK)⁻¹ : Kˣ).val ∈ primeLocalSubalgebra K p := by
    intro p _ hp
    obtain ⟨-, _, -⟩ := h₁ p hp
    obtain ⟨y', hy⟩ := exists_keyPB_ring y (algebraMap S (primeLocalSubalgebra K p))
    haveI : CharZero (primeLocalSubalgebra K p) := (primeLocalSubalgebra K p).val.toRingHom.charZero
    obtain ⟨u, hu⟩ := exists_unit_dvr hF hU _ y'
    have e := hu _ K (primeLocalSubalgebra K p).val.toRingHom xK rfl
      (GlobalTheory.KeyCancel.keyPB_cancel _ _ _ y y' xK _ _ hy hK)
    have e' : κ K xK = Units.map (primeLocalSubalgebra K p).val.toRingHom.toMonoidHom u := Units.ext e
    rw [e', ← map_inv]
    exact ⟨u.val.2, u⁻¹.val.2⟩
  obtain ⟨a, ha⟩ := (h₂ _).2 fun p _ hp => (key p hp).1
  obtain ⟨b, hb⟩ := (h₂ _).2 fun p _ hp => (key p hp).2
  have hab : a * b = 1 := IsFractionRing.injective S K (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  exact ⟨Units.mkOfMulEqOne a b hab, valueAt_bot hF hK ha.symm⟩
end GlobalTheory.KeySmoothBase
