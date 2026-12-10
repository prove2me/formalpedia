-- Prove2me | Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:07:22.995075+00:00
-- url     : https://prove2.me/theorems/23c30593-781f-50b0-8a44-96d209326e3c
-- title:
--   Harris Taylor Tensor Order Alg Equiv Matrix Char Zero
-- statement:
--   Definitions and structural lemmas for Harris Taylor Tensor Order Alg Equiv Matrix Char Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTensorOrderAlgEquivMatrixCharZero.lean

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_PrimSec_exists_of_eq
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_36.hex_05.Thm_GlobalTheory_UPel_HT_Datum_actQ_injective
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_UPel_HT_Datum_actQ_mem_algO
import Theorems.hex_70.hex_09.Thm_GlobalTheory_UPel_HT_Datum_center_algO
import Theorems.hex_dd.hex_0d.Thm_GlobalTheory_UPel_HT_Datum_centralizer_algO
import Theorems.hex_70.hex_58.Thm_GlobalTheory_UPel_HT_Datum_coe_actInt
import Theorems.hex_4d.hex_14.Thm_GlobalTheory_UPel_HT_Datum_exists_of_mem_algO
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul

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
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.UPel.HT.MoritaChar0
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
theorem actF_mem_algO (x : D.F) : ((D.actF x : D.endO) : Module.End ℚ D.VQ) ∈ D.algO := by
  rw [← (integralBasis D.F).sum_repr x, map_sum]
  rw [AddSubmonoidClass.coe_finset_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [map_smul, Subalgebra.coe_smul, integralBasis_apply, D.actF_coe, D.coe_actInt]
  exact Subalgebra.smul_mem _ (D.actQ_mem_algO _) _
def toAlgO : D.F →+* D.algO :=
  (D.endO.val.toRingHom.comp D.actF.toRingHom).codRestrict D.algO (actF_mem_algO D)
theorem toAlgO_comm (x : D.F) (a : D.algO) : toAlgO D x * a = a * toAlgO D x := by
  have h : ((D.actF x : D.endO) : Module.End ℚ D.VQ) ∈ Subalgebra.centralizer ℚ (D.algO : Set (Module.End ℚ D.VQ)) := by
    rw [D.centralizer_algO]; exact (D.actF x).2
  rw [Subalgebra.mem_centralizer_iff] at h
  exact Subtype.ext (h a a.2).symm
def algebraFAlgO : Algebra D.F D.algO := (toAlgO D).toAlgebra' (toAlgO_comm D)
attribute [local instance] algebraFAlgO
instance towerQFAlgO : IsScalarTower ℚ D.F D.algO :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
instance finFAlgO : FiniteDimensional D.F D.algO := Module.Finite.of_restrictScalars_finite ℚ D.F D.algO
instance centralFAlgO : Algebra.IsCentral D.F D.algO := by
  refine ⟨fun z hz => ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨c, hc⟩ := D.center_algO z z.2 fun h hh => congrArg Subtype.val (hz ⟨h, hh⟩)
  exact Algebra.mem_bot.2 ⟨c, Subtype.ext hc.symm⟩
end GlobalTheory.UPel.HT.MoritaChar0
namespace GlobalTheory.UPel.HT.MoritaChar0
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
attribute [local instance] algebraFAlgO
def algebraOFAlgO : Algebra (𝓞 D.F) D.algO :=
  ((algebraMap D.F D.algO).comp (algebraMap (𝓞 D.F) D.F)).toAlgebra' fun _ _ => Algebra.commutes _ _
attribute [local instance] algebraOFAlgO
instance towerOFAlgO : IsScalarTower (𝓞 D.F) D.F D.algO := IsScalarTower.of_algebraMap_eq fun _ => rfl
def ordToAlgO : D.O →ₐ[𝓞 D.F] D.algO where
  toRingHom := D.actQ.codRestrict D.algO D.actQ_mem_algO
  commutes' c := by
    apply Subtype.ext
    show D.actQ (algebraMap (𝓞 D.F) D.O c) = ((D.actF (c : D.F) : D.endO) : Module.End ℚ D.VQ)
    rw [D.actF_coe, D.coe_actInt]
instance isLocalizedModule_ordToAlgO :
    IsLocalizedModule (nonZeroDivisors (𝓞 D.F)) (ordToAlgO D).toLinearMap where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hs : ((s : 𝓞 D.F) : D.F) ≠ 0 := by
      intro h
      exact nonZeroDivisors.coe_ne_zero s (RingOfIntegers.coe_eq_zero_iff.1 h)
    have key : ∀ a : D.algO, algebraMap (𝓞 D.F) (Module.End (𝓞 D.F) D.algO) s a = ((s : 𝓞 D.F) : D.F) • a := by
      intro a
      rw [Module.algebraMap_end_apply, ← algebraMap_smul D.F (s : 𝓞 D.F) a]
    refine ⟨fun a b h => ?_, fun a => ⟨((s : 𝓞 D.F) : D.F)⁻¹ • a, ?_⟩⟩
    · rw [key, key] at h
      exact smul_right_injective _ hs h
    · rw [key, smul_inv_smul₀ hs]
  surj y := by
    obtain ⟨q, x, hx⟩ := D.exists_of_mem_algO y.2
    refine ⟨(q.num • x, ⟨(q.den : 𝓞 D.F), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_ne_zero)⟩), ?_⟩
    apply Subtype.ext
    show (((q.den : 𝓞 D.F) • y : D.algO) : Module.End ℚ D.VQ) = D.actQ (q.num • x)
    rw [Nat.cast_smul_eq_nsmul, AddSubmonoidClass.coe_nsmul, hx, map_zsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      ← Int.cast_smul_eq_zsmul ℚ, Rat.den_mul_eq_num]
  exists_of_eq h := ⟨1, by rw [one_smul, one_smul]; exact D.actQ_injective (congrArg Subtype.val h)⟩
end GlobalTheory.UPel.HT.MoritaChar0
namespace GlobalTheory.UPel.HT.MoritaChar0
attribute [local instance] algebraFAlgO algebraOFAlgO
end GlobalTheory.UPel.HT.MoritaChar0


