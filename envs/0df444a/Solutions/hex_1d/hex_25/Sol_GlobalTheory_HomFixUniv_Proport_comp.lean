-- Prove2me | solution 1 for GlobalTheory.HomFixUniv.Proport.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:30:44.143863+00:00
-- url     : https://prove2.me/submissions/aa7eb242-da56-4205-aaef-18227ca4586b

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_c2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineSpaceMorphismOfCoordinatesStatement
import Definitions.hex_75.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalToUnitTensorIsPullbackIsIsoStatement
import Definitions.hex_a9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitTensorStructureMapFlatProjectiveUnivClosedStatement
import Definitions.hex_81.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGeneratingCombinationMatrixLocusStatement
import Definitions.hex_fa.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedLocusHomogeneousEquationsSectionsStatement
import Definitions.hex_b1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearNormalisationClosedSubschemeStatement
import Definitions.hex_95.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFormsIffProportionalPullbacksStatement
import Definitions.hex_40.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackSectionsProportionalToCombinationsStatement
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsEmbedOfBaseChangeStableBasisStatement
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZeroSectionValueInPowerFrameStatement
import Definitions.hex_d0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestHomMatrixGeneratesNormalisedStatement
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestHomMatrixOfProportionalGeneratingCombinatiStatement
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpHomOfProportionalGeneratingCombinationsStatement
import Definitions.hex_df.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedLocusPullbackLineBundlesIsomorphicStatement
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImmersedClosedOpenIntersectionStatement
import Definitions.hex_7f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocallyClosedUniversalHomMatrixScheme
import Theorems.hex_a8.hex_c1.Thm_GlobalTheory_HomFixUniv_comb_comp
import Theorems.hex_ec.hex_f2.Thm_GlobalTheory_ExpUniq_gs_comp
import Theorems.hex_1b.hex_19.Thm_GlobalTheory_FrameCmp_gs_comp
import Theorems.hex_cd.hex_0c.Thm_GlobalTheory_FramePull_gs_comp
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_HomFixOpen_comb_comp
import Theorems.hex_15.hex_a0.Thm_GlobalTheory_KerGermInj_gs_comp
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LiftTest_gs_comp
import Theorems.hex_8c.hex_5a.Thm_GlobalTheory_LinDescent_gs_comp
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_MulSplit_gs_comp
import Theorems.hex_f8.hex_09.Thm_GlobalTheory_OneBasis_TabMap_gs_comp
import Theorems.hex_ce.hex_50.Thm_GlobalTheory_OneBasis_ThMove_gs_comp
import Theorems.hex_2c.hex_2f.Thm_GlobalTheory_PushInv_gs_comp
import Theorems.hex_0b.hex_f3.Thm_GlobalTheory_Reg_VecEig_comb_comp
import Theorems.hex_d1.hex_ce.Thm_GlobalTheory_SecMove_gs_comp
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_SecRingIso_gs_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_UU_IntExp_gs_comp
import Theorems.hex_30.hex_d4.Thm_GlobalTheory_ZH_PolAgree_gs_comp
import Theorems.hex_d4.hex_a3.Thm_GlobalTheory_ZJ_OmTest_gs_comp
import Theorems.hex_5a.hex_2b.Thm_GlobalTheory_ZJ_TestNorm_gs_comp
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
import Theorems.hex_f2.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv
variable {mA mB : ℕ}
namespace GlobalTheory.HomFixUniv
namespace Proport
theorem _root_.solution {A₀ B₀ X X₂ T T₂ : Scheme.{0}} {N : LB A₀} {H : LB B₀} {a : Fin mA → LB.Sec N}
    {b : Fin mB → LB.Sec H} {φ : X ⟶ A₀} {p : X ⟶ T} {Ψ : X ⟶ B₀} {c : Fin mA → Fin mB → Γ(T, ⊤)}
    (hp : Proport a b φ p Ψ c) (r : X₂ ⟶ X) (h : T₂ ⟶ T) (p₂ : X₂ ⟶ T₂) (e : p₂ ≫ h = r ≫ p) :
    Proport a b (r ≫ φ) p₂ (r ≫ Ψ) (fun i j => h.appTop (c i j)) := by
  intro z q k hq hk j j'
  rw [comb_comp a φ p c r h p₂ e z q hq, comb_comp a φ p c r h p₂ e z q hq, gs_comp r Ψ z _ hk,
    gs_comp r Ψ z _ hk, ← map_mul, ← map_mul, hp (r z) q k hq hk j j']
end Proport
end GlobalTheory.HomFixUniv
