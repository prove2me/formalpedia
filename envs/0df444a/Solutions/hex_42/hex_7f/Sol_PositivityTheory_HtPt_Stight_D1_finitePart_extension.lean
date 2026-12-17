-- Prove2me | solution 1 for PositivityTheory.HtPt.Stight.D1.finitePart_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:36:59.797062+00:00
-- url     : https://prove2.me/submissions/fc9cb788-e304-4df0-848b-38d74fb9a072

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_43.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerMapLocallyQuasiFiniteStatement
import Definitions.hex_ed.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerMapFlatSemiabelianStatement
import Definitions.hex_db.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThickeningGroupHomExtendsStatement
import Definitions.hex_9e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SplitTorusExtensionTorsionStatement
import Definitions.hex_0d.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveLeftOfFibre
import Definitions.hex_ac.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionGroupOpenImmersionLiftStatement
import Definitions.hex_97.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformizationThickeningCompatStatement
import Definitions.hex_ae.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsOfTorsionKernelStatement
import Definitions.hex_05.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsOfClosedSubgroupStatement
import Definitions.hex_e9.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteMapEqOfThickeningsEqStatement
import Definitions.hex_10.hex_11.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinitePartExtensionCore
import Theorems.hex_20.hex_34.Thm_PositivityTheory_HtPt_Stight_D1_gt_q_compat
import Theorems.hex_e1.hex_fb.Thm_PositivityTheory_HtPt_Stight_D1_finitePart_extension_core
import Theorems.hex_3a.hex_39.Thm_GlobalTheory_T_uniformization_thickening_compat
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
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
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Stight PositivityTheory.HtPt.Stight.D1
namespace PositivityTheory.HtPt.Stight.D1
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [CharZero R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (D : DegData R (IsLocalRing.maximalIdeal R)) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre (IsLocalRing.maximalIdeal R) D A G) (N : ℕ), 1 ≤ N → ∀ (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (i : Γ.G.left ⟶ G.left), Γ.IsTorsionAlong G (𝟙 _) N i → ∀ (H : Type) [CommGroup H] [Finite H] (Γf : QFGroup R H) (u : Γf.G ⟶ Γ.G) [IsMonHom u], IsOpenImmersion u.left → IsFinite Γf.G.hom → (∀ g : Γ.G.left, Γ.G.hom g = IsLocalRing.closedPoint R → g ∈ Set.range u.left) → ∃ (M C : Type) (_ : CommGroup M) (_ : CommGroup C) (ΓM : QFGroup R M) (ΓB : QFGroup R C) (iM : ΓM.G.left ⟶ (splitTorus (Spec (CommRingCat.of R)) D.toPre.X).left) (iB : ΓB.G.left ⟶ D.toPre.P.A.left) (a : ΓM.G ⟶ Γf.G) (b : Γf.G ⟶ ΓB.G), ΓM.IsTorsionAlong _ (𝟙 _) N iM ∧ ΓB.IsTorsionAlong D.toPre.P.A (𝟙 _) N iB ∧ IsMonHom a ∧ IsMonHom b ∧ IsClosedImmersion a.left ∧ Flat b.left ∧ Surjective b.left ∧ IsPullback a (toUnit _) b η[ΓB.G] ∧ ∀ (e : ℕ) (Y : Scheme.{0}) (y : Y ⟶ Γf.G.left) (y' : Y ⟶ (thickObj R (IsLocalRing.maximalIdeal R) e G).left), y' ≫ (fstG (IsLocalRing.maximalIdeal R) e G).left = y ≫ u.left ≫ i → y ≫ b.left ≫ iB = y' ≫ (U.gt e).pG.left := by
  intro R _ _ _ _ _ _ D A G _ _ U N hN T _ _ Γ i hi H _ _ Γf u _ hop hfin hcl
  have hq0 : QuasiCompact (U.gt 0).q.left := by
    have := (U.gt 0).q_affine
    infer_instance
  exact finitePart_extension_core R G D.toPre.P.A D.toPre.X (fun e => (U.gt e).q) (fun e => (U.gt e).i) D.toPre.P.isAb
    (fun e => (U.gt e).q_hom) (fun e => (U.gt e).i_hom) (gt_q_compat R _ D A G U)
    (GlobalTheory.T.uniformization_thickening_compat R _ D A G U) (fun e => (U.gt e).isKernel.w) (U.gt 0).q_flat (U.gt 0).q_surj hq0 (U.gt 0).isKernel N hN T Γ i hi H Γf u hop hfin hcl
end PositivityTheory.HtPt.Stight.D1
