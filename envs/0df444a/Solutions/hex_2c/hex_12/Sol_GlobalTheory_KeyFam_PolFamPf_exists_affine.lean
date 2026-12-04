-- Prove2me | solution 1 for GlobalTheory.KeyFam.PolFamPf.exists_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:36.504293+00:00
-- url     : https://prove2.me/submissions/83ee3c08-36d0-4b4f-bf70-b94a416ee627

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_23.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAlgHomOfFiniteTypeOfIsAlgClosed
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenLeOfIsQProjOver
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_3f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointOfPerLev
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPerLev
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_19.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundleStatement
import Definitions.hex_bf.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponentStatement
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GeomIntegralOfEtaleFaithfullyFlatCoverStatement
import Definitions.hex_08.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyStandardLevelPointsSameComponentStatement
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberFieldStatement
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNumberFieldPointSiegelFamilyKnownValueStatement
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtaleStatement
import Definitions.hex_9b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTwStatement
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PolarizedFamilyOfThetaUniformization
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c8.hex_fb.Thm_GlobalTheory_exists_isAffineOpen_le_of_isQProjOver
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.KeyFam GlobalTheory.KeyFam.PolFamPf
open GlobalTheory.ZM.SiegPull GlobalTheory.CoordToExt
namespace GlobalTheory.KeyFam.PolFamPf
theorem _root_.solution {K : Type} [CommRing K] {X : Scheme.{0}} (s : X ⟶ Sp K) (hs : IsQProjOver s)
    {K₁ K₂ : Type} [Field K₁] [Field K₂] (p : Sp K₁ ⟶ X) (q : Sp K₂ ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (i : Sp R ⟶ X) (a : K →+* R) (p' : R →+* K₁) (q' : R →+* K₂),
      IsOpenImmersion i ∧ i ≫ s = spMap a ∧ spMap p' ≫ i = p ∧ spMap q' ≫ i = q := by
  obtain ⟨V, hV, hF, -⟩ := exists_isAffineOpen_le_of_isQProjOver K X s hs (Set.range p ∪ Set.range q) ⊤
    ((Set.finite_range _).union (Set.finite_range _)) (fun _ _ => trivial)
  have hr : Set.range hV.fromSpec = V := hV.range_fromSpec
  refine ⟨Γ(X, V), inferInstance, hV.fromSpec, (Spec.preimage (hV.fromSpec ≫ s)).hom,
    (Spec.preimage (IsOpenImmersion.lift hV.fromSpec p (hr ▸ Set.subset_union_left.trans hF))).hom,
    (Spec.preimage (IsOpenImmersion.lift hV.fromSpec q (hr ▸ Set.subset_union_right.trans hF))).hom,
    inferInstance, (Spec.map_preimage _).symm, ?_, ?_⟩
  · exact (congrArg (· ≫ hV.fromSpec) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)
  · exact (congrArg (· ≫ hV.fromSpec) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)
end GlobalTheory.KeyFam.PolFamPf
