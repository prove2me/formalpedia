-- Prove2me | solution 1 for GlobalTheory.KeySmoothBase.valueAt_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:19:07.756778+00:00
-- url     : https://prove2.me/submissions/26d63872-714e-4747-b77d-c37097edc050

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
import Theorems.hex_4c.hex_53.Thm_GlobalTheory_KeySmoothBase_ValueAt_specialize
import Theorems.hex_a0.hex_13.Thm_GlobalTheory_KeySmoothBase_isDiscreteValuationRing_atPrime_span
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_59.hex_26.Thm_ReciprocityTheory_CA_AB_RegA_IsRegularLocalRing_ringKrullDim_quotient_span_singleton_add_one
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
theorem _root_.solution (hF : FieldClause κ) (hU : UnitClause κ) (n : ℕ) :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (y : KeyIn R) (u : R),
      (IsLocalRing.maximalIdeal R).spanFinrank = n → ValueAt κ y u ⊥ →
      ValueAt κ y u (IsLocalRing.maximalIdeal R) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R _ _ y u hn h
  by_cases hsq : IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2
  · rwa [ReciprocityTheory.CA.AB.RegA.IsRegularLocalRing.maximalIdeal_eq_bot_of_le_sq R hsq]
  obtain ⟨π, hπ, hπ2⟩ := SetLike.not_le_iff_exists.1 hsq
  haveI := ReciprocityTheory.CA.AB.RegA.IsRegularLocalRing.isDomain R
  haveI := ReciprocityTheory.CA.AB.RegA.IsRegularLocalRing.quotient_span_singleton hπ hπ2
  haveI := ReciprocityTheory.CA.AB.RegA.IsRegularLocalRing.isDomain (R ⧸ Ideal.span {π})
  haveI : (Ideal.span {π}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
  haveI := isDiscreteValuationRing_atPrime_span (π := π) (fun h0 => hπ2 (h0 ▸ Ideal.zero_mem _))
  have hd := ReciprocityTheory.CA.AB.RegA.IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hπ hπ2
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← IsRegularLocalRing.spanFinrank_maximalIdeal, hn] at hd
  have hd' : (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {π})).spanFinrank + 1 = n := by exact_mod_cast hd
  obtain ⟨y', hy⟩ := exists_keyPB_ring y (Ideal.Quotient.mk (Ideal.span {π}))
  have h' := ih _ (by omega) (R ⧸ Ideal.span {π}) y' _ rfl
    ((h.specialize hF hU (Ideal.span {π})).map_bot _ Ideal.mk_ker hy)
  intro K _ _ f x hf hx
  have hz : ∀ a ∈ Ideal.span {π}, f a = 0 := fun a ha =>
    (show Ideal.span {π} ≤ RingHom.ker f from hf ▸ (Ideal.span_singleton_le_iff_mem _).2 hπ) ha
  let g := Ideal.Quotient.lift (Ideal.span {π}) f hz
  have e : g.comp (Ideal.Quotient.mk _) = f := RingHom.ext fun a => Ideal.Quotient.lift_mk (Ideal.span {π}) f hz
  have hk : RingHom.ker g = IsLocalRing.maximalIdeal _ := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top g)) fun a ha => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have : a ∈ RingHom.ker f := by
      rw [hf]
      exact fun hu => ha (hu.map _)
    exact this
  exact h' K g x hk (GlobalTheory.KeyCancel.keyPB_cancel _ _ _ y y' x _ _ hy (e.symm ▸ hx))
end GlobalTheory.KeySmoothBase
