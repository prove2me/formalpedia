-- Prove2me | solution 1 for GlobalTheory.FamGlue.hasTh_iff_secCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:54.34575+00:00
-- url     : https://prove2.me/submissions/b9a235d4-78c4-4b03-a578-4af1550f7aa2

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_e8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePointsStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_b4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VeryDenseClosedPointObjectsOfMinimalPrimesStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianSchemeStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyOverThetaPointScheme
import Theorems.hex_77.hex_c8.Thm_GlobalTheory_FamGlue_exists_away_lift
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_FamGlue_span_eq_top_of_coset
import Theorems.hex_96.hex_46.Thm_GlobalTheory_GenericObject_hasTh_unit_mul
import Theorems.hex_2b.hex_0f.Thm_GlobalTheory_GenericSpread_hasTh_unit_mul
import Theorems.hex_da.hex_87.Thm_GlobalTheory_T_hasThetaConstants_ring_baseChange
import Theorems.hex_81.hex_42.Thm_GlobalTheory_T_isSectionCoordinateVector_of_locally_on_ring
import Theorems.hex_d4.hex_cc.Thm_GlobalTheory_T_thetaConstants_unique_up_to_unit
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_T_thetaCosetNonvanishing_of_hasTh
import Theorems.hex_73.hex_9b.Thm_GlobalTheory_ThetaClosed_hasTh_of_local
import Theorems.hex_0d.hex_6d.Thm_GlobalTheory_ThetaClosed_hasTh_unit_mul
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_ZM_Coord_secCoord_bc_scale_unique
import Theorems.hex_f5.hex_07.Thm_GlobalTheory_ZM_ThIdeal_hasTh_unit_mul
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open GlobalTheory GlobalTheory.FamGlue
open ShapePull ThetaClosed
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}
namespace GlobalTheory.FamGlue
theorem _root_.solution (h₁ : Out.Laws) (h₂ : Out.Laws2) (ho : Odd N') (h2 : 2 ≤ N') {X : Scheme.{0}} {s : X ⟶ Sp o}
    (t : TObj g (N' ^ 2) J b s) (M : LB X) (hM : M.IsLB) (th : Ix g (N' ^ 2) → M.Sec)
    (H : ∀ p : X, ∃ (R : Type) (_ : CommRing R) (x : Sp R ⟶ X) (v : Ix g (N' ^ 2) → R),
      IsOpenImmersion x ∧ p ∈ Set.range x ∧ SecCoord M th x v ∧ t.HasTh x v)
    (R : Type) [CommRing R] (x : Sp R ⟶ X) (v : Ix g (N' ^ 2) → R) : t.HasTh x v ↔ SecCoord M th x v := by
  have sp : ∀ (R : Type) [CommRing R] (x : Sp R ⟶ X) (v : Ix g (N' ^ 2) → R), t.HasTh x v →
      Ideal.span (Set.range v) = ⊤ := fun R _ x v h => span_eq_top_of_coset fun q hq =>
    T.thetaCosetNonvanishing_of_hasTh h₁ h₂ o g N' J b X s t N' R x v q h2 dvd_rfl h hq
  have key : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal, ∃ w,
      SecCoord M th (spMap (algebraMap R (Localization.Away f)) ≫ x) w ∧
      t.HasTh (spMap (algebraMap R (Localization.Away f)) ≫ x) w := fun p => by
    obtain ⟨R', _, x', v', _, hp, a, c⟩ := H (x p)
    obtain ⟨f, hf, z, e⟩ := exists_away_lift x x' p hp
    exact ⟨f, hf, fun i => z (v' i), e ▸ (Coord.secCoord_bc_scale_unique X M _ th R' x' v' hM a).1 _ z,
      e ▸ T.hasThetaConstants_ring_baseChange h₂ o g N' J b X s t R' _ z x' v' c⟩
  refine ⟨fun h => T.isSectionCoordinateVector_of_locally_on_ring X M _ th R x v hM (sp R x v h) fun p => ?_,
    fun h => hasTh_of_local t ho fun q hq => ?_⟩
  · obtain ⟨f, hf, w, a, c⟩ := key p
    refine ⟨Localization.Away f, inferInstance, algebraMap R _, inferInstance,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf, ?_⟩
    obtain ⟨u, hu⟩ := T.thetaConstants_unique_up_to_unit h₁ h₂ o g N' J b X s t _ _ w _ c
      (T.hasThetaConstants_ring_baseChange h₂ o g N' J b X s t R _ (algebraMap R (Localization.Away f)) x v h) (sp _ _ _ c)
    rw [funext hu]
    exact (Coord.secCoord_bc_scale_unique X M _ th _ _ w hM a).2.1 u
  · obtain ⟨f, hf, w, a, c⟩ := key ⟨q, hq⟩
    refine ⟨f, hf, ?_⟩
    obtain ⟨u, hu⟩ := (Coord.secCoord_bc_scale_unique X M _ th _ _ w hM a).2.2 _
      ((Coord.secCoord_bc_scale_unique X M _ th R x v hM h).1 _ (algebraMap R (Localization.Away f)))
    rw [funext hu]
    exact hasTh_unit_mul t u c
end GlobalTheory.FamGlue
