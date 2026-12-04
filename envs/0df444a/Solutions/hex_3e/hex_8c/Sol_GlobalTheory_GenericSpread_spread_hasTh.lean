-- Prove2me | solution 1 for GlobalTheory.GenericSpread.spread_hasTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:19.203525+00:00
-- url     : https://prove2.me/submissions/717180fd-be46-4302-b3fc-d7bf34dea775

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_cb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoGenericSpreadsOutStatement
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescentStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_9f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBaseStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaPointShapePrimitivityNearGeneric
import Theorems.hex_2b.hex_0f.Thm_GlobalTheory_GenericSpread_hasTh_unit_mul
import Theorems.hex_ac.hex_c8.Thm_GlobalTheory_GenericSpread_exists_eq_mul_of_field
import Theorems.hex_b2.hex_c3.Thm_GlobalTheory_GenericSpread_exists_hasTh_away
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_GenericSpread_spMap_comp
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_da.hex_87.Thm_GlobalTheory_T_hasThetaConstants_ring_baseChange
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.GenericSpread
namespace GlobalTheory.GenericSpread
theorem _root_.solution (hL : Out.Laws) (hL2 : Out.Laws2) {o : Type} [CommRing o] {g N' : ℕ} {J : Type}
    {b : TBase o (N' ^ 2)} (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {s : Sp R ⟶ Sp o} (t : TObj g (N' ^ 2) J b s) (v : Ix g (N' ^ 2) → R)
    (H : t.HasTh (spMap (algebraMap R K)) (fun a => algebraMap R K (v a))) :
    ∃ f : R, f ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ f) →
      t.HasTh (spMap φ) (fun a => φ (v a)) := by
  obtain ⟨f, hf, w, Hw⟩ := exists_hasTh_away hL hL2 t H.1
  have pull : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') (hu : IsUnit (φ f)),
      t.HasTh (spMap φ) (fun a => IsLocalization.Away.lift f hu (w a)) := fun R' _ φ hu => by
    have := GlobalTheory.T.hasThetaConstants_ring_baseChange hL2 o g N' J b _ s t _ R' (IsLocalization.Away.lift f hu) _ w Hw
    rwa [spMap_comp, IsLocalization.Away.lift_comp] at this
  have inj := IsFractionRing.injective R K
  have hK : IsUnit (algebraMap R K f) := ((map_ne_zero_iff _ inj).2 hf).isUnit
  obtain ⟨c, hc, e⟩ := exists_eq_mul_of_field hL hL2 (pull K _ hK) H
  obtain ⟨a, a', ha', rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have ha0' : a' ≠ 0 := nonZeroDivisors.ne_zero ha'
  have ha0 : a ≠ 0 := fun h => hc (by rw [h, map_zero, zero_div])
  have linj : Function.Injective (IsLocalization.Away.lift (S := Localization.Away f) f hK) := by
    unfold IsLocalization.Away.lift
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro h
      rw [IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf) h]
    · intro h
      rw [inj h]
  have e' : ∀ i, algebraMap R (Localization.Away f) (a' * v i) = algebraMap R _ a * w i := fun i => by
    apply linj
    have := e i
    beta_reduce at this
    rw [IsLocalization.Away.lift_eq, map_mul (IsLocalization.Away.lift f hK), IsLocalization.Away.lift_eq, map_mul, this, ← _root_.mul_assoc,
      mul_div_cancel₀ _ ((map_ne_zero_iff _ inj).2 ha0')]
  refine ⟨f * (a * a'), mul_ne_zero hf (mul_ne_zero ha0 ha0'), fun R' _ φ hu => ?_⟩
  rw [map_mul, map_mul] at hu
  have u₁ := isUnit_of_mul_isUnit_left hu
  have u₂ := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu)
  obtain ⟨u₃, hu₃⟩ := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)
  refine hasTh_unit_mul ((u₃⁻¹ : R'ˣ) * φ a) ((u₃⁻¹).isUnit.mul u₂) (fun i => ?_) (pull R' φ u₁)
  have := congrArg (IsLocalization.Away.lift f u₁) (e' i)
  rw [map_mul (IsLocalization.Away.lift f u₁), IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_mul,
    ← hu₃] at this
  beta_reduce
  rw [_root_.mul_assoc, ← this, Units.inv_mul_cancel_left]
end GlobalTheory.GenericSpread
