-- Prove2me | solution 1 for GlobalTheory.AbelianLocusNormalisation.isProper_of_abLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:45.63614+00:00
-- url     : https://prove2.me/submissions/aa1bda3c-add3-47b6-90e8-ddd29cbd519f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_07.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmplePrincipalOfGenericFibreDvrStatement
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverBaseChangeOfProperQuasiProjectiveStatement
import Definitions.hex_75.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfPolarisedAtEveryPointStatement
import Definitions.hex_fa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KernelTrivialOfEveryPointCoveredStatement
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullLevelObjectOfCoveringPullbacksStatement
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionLevelExtendsFromDenseOpenNormalStatement
import Definitions.hex_f9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoNearNormalPointOfFiniteBirationalStatement
import Definitions.hex_75.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjectOfGenericFibreDvrStatement
import Definitions.hex_5e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullLevelObjectPullbackExistsAndFullStatement
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullbackStatement
import Definitions.hex_1c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AmpleDeterminantFramesPullbackOfIsAffineHomStatement
import Definitions.hex_17.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProperOfCompleteDVRLiftGenericStatement
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_69.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfCommonGenericFibre
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusOpenFamilyOverLevel
import Theorems.hex_3c.hex_68.Thm_GlobalTheory_AbelianLocusNormalisation_exists_pull
import Theorems.hex_de.hex_ab.Thm_GlobalTheory_AbelianLocusNormalisation_exists_comp
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_AbelianLocusNormalisation_exists_cancel
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_pull
import Theorems.hex_71.hex_ca.Thm_GlobalTheory_AbelianLocusNormalisation_isAbelianScheme_of_isProper
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_9e.hex_3a.Thm_GlobalTheory_AbelianLocusNormalisation_separated_finiteType_of_isQProjOver
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_AmpPull_exists_pull
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_af.hex_91.Thm_GlobalTheory_T_isProper_of_completeDVR_lift_generic
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_25.hex_75.Thm_GlobalTheory_isAbelianScheme_of_common_generic_fibre
import Theorems.hex_63.hex_f0.Thm_GlobalTheory_range_subset_abLocus_of_isProper
import Theorems.hex_f1.hex_e9.Thm_GlobalTheory_valuative_lift_of_isProper
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.AbelianLocusNormalisation
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.AbelianLocusNormalisation
theorem _root_.solution (hE : GlobalTheory.LN.HomExtSt) {R : Type} [CommRing R] [IsNoetherianRing R] {Z M : Scheme.{0}}
    {sZ : Z ⟶ Sp R} {sM : M ⟶ Sp R} (hZ : IsProjOver sZ) (hM : IsQProjOver sM) {t : SAB H Z} {tM : SAB H M}
    (hp : IsProper tM.G.hom) {U : Z.Opens} (hU : abLocus t.G ⊆ U) {u : U.toScheme ⟶ M} (hu : u ≫ sM = U.ι ≫ sZ)
    {tU : SAB H U.toScheme} (mU : SABMap tU t U.ι) (mM : SABMap tU tM u) : IsProper u := by
  have := isProper_of_isProjOver hZ
  obtain ⟨_, _⟩ := separated_finiteType_of_isQProjOver hM
  have : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian sM
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  refine GlobalTheory.T.isProper_of_completeDVR_lift_generic R _ M u sM ‹_› ?_ fun V K _ _ _ _ _ _ _ x y _ hxy => ?_
  · obtain ⟨N, i, hi, e⟩ := hZ
    exact ⟨N, U.ι ≫ i, inferInstance, inferInstance, by rw [hu, Category.assoc, e]⟩
  obtain ⟨z, hz, -⟩ := valuative_lift_of_isProper sZ (x ≫ U.ι) (y ≫ sM)
    (by rw [Category.assoc, ← hu, reassoc_of% hxy])
  obtain ⟨tz, ⟨mz⟩⟩ := exists_pull z t
  obtain ⟨ty, ⟨my⟩⟩ := exists_pull y tM
  obtain ⟨tx, ⟨mx⟩⟩ := exists_pull x tU
  obtain ⟨a, -⟩ := exists_comp mx mU rfl
  obtain ⟨b, -⟩ := exists_comp mx mM rfl
  obtain ⟨a', -⟩ := exists_cancel mz a hz
  obtain ⟨b', -⟩ := exists_cancel my b hxy.symm
  have hA : IsAbelianScheme tz.G := isAbelianScheme_of_common_generic_fibre ty.G tz.G
    (isAbelianScheme_of_isProper ty (isProper_pull my hp)) tz.semi (fun f hf => by
      obtain ⟨F, hF, -⟩ := hE V K ty.G tz.G ty.semi tz.semi f hf
      exact ⟨F, hF.2⟩) tx.G b'.cart a'.cart
  have := hA.proper
  have hr : Set.range z ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact (range_subset_abLocus_of_isProper t.semi mz.cart.1).trans hU
  exact ⟨IsOpenImmersion.lift U.ι z hr, by rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, hz]⟩
end GlobalTheory.AbelianLocusNormalisation
