-- Prove2me | solution 1 for GlobalTheory.MBLow.BaseChRig.powIso_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:18:48.539756+00:00
-- url     : https://prove2.me/submissions/8df6b901-9e92-41d3-9db7-cb9317f3c654

import Mathlib
import Definitions.hex_3d.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtAlong
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackPrj
import Definitions.hex_5e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRPowIso
import Theorems.hex_61.hex_e7.Thm_GlobalTheory_MBLow_BaseChRig_valR_map
import Theorems.hex_79.hex_df.Thm_GlobalTheory_MBLow_BaseChRig_valR_app
import Theorems.hex_4a.hex_10.Thm_GlobalTheory_MBLow_BaseChRig_valR_spMap
import Theorems.hex_1e.hex_23.Thm_GlobalTheory_MBLow_BaseChRig_valR_gen
import Theorems.hex_ce.hex_45.Thm_GlobalTheory_MBLow_BaseChRig_valR_powIso
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.BaseChRig
namespace GlobalTheory.MBLow.BaseChRig
theorem _root_.solution : ∀ (K K' : Type) [Field K] [Field K'] (f : K →+* K') (x : KeyIn K) (n : ℕ) (i : x.P.L.ι) (i' : (GlobalTheory.MBLow.BaseCh.key x f).P.L.ι), ⊤ ≤ (eSec x.P.A) ⁻¹ᵁ x.P.L.U i → ⊤ ≤ (eSec (GlobalTheory.MBLow.BaseCh.key x f).P.A) ⁻¹ᵁ (GlobalTheory.MBLow.BaseCh.key x f).P.L.U i' → valR (X := (GlobalTheory.MBLow.BaseCh.key x f).P.A.left) (eSec (GlobalTheory.MBLow.BaseCh.key x f).P.A) _ ((GlobalTheory.MBLow.BaseCh.powIso x.P.L (GlobalTheory.MBLow.BaseCh.prj x f) n).s (fun _ => i', fun _ _ => i)).val * f (valR (X := Sp K) (𝟙 _) _ (x.rig.s fun _ => i).val) ^ n = valR (X := Sp K') (𝟙 _) _ ((GlobalTheory.MBLow.BaseCh.key x f).rig.s fun _ => i').val ^ n := by
  intro K K' _ _ f x n i i' hi hi'
  have he := BaseCh.eSec_prj x f
  have hj : ⊤ ≤ (eSec x.P.A) ⁻¹ᵁ x.P.L.U (i' PUnit.unit) := by
    intro q _
    have h1 : (eSec (BaseCh.pol x f).A ≫ BaseCh.prj x f) (default : Sp K') ∈ x.P.L.U (i' PUnit.unit) :=
      Set.mem_iInter.1 (hi' (Set.mem_univ (default : Sp K'))) PUnit.unit
    rw [he] at h1
    have h2 : (q : Sp K) = spMap f (default : Sp K') := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [h2]
    exact h1
  have a := valR_powIso f x.P.L (BaseCh.prj x f) (eSec x.P.A) (eSec (BaseCh.pol x f).A) he n i i' hj hi hi'
  have b := valR_gen x.P.L (eSec x.P.A) x.rig x.rig_gen (i' PUnit.unit) i hj hi
  have hB : ⊤ ≤ (𝟙 (Sp K')) ⁻¹ᵁ ((BaseCh.pol x f).L.pull (eSec (BaseCh.pol x f).A)).U (fun _ => i') :=
    fun q hq => Set.mem_iInter.2 fun _ => hi' hq
  have hC : ⊤ ≤ (𝟙 (Sp K)) ⁻¹ᵁ (x.P.L.pull (eSec x.P.A)).U (fun _ => i' PUnit.unit) :=
    fun q hq => Set.mem_iInter.2 fun _ => hj hq
  have c : valR (X := Sp K') (𝟙 _) _ ((BaseCh.key x f).rig.s fun _ => i').val =
      f (valR (X := Sp K) (𝟙 _) _ (x.rig.s fun _ => i' PUnit.unit).val) := by
    refine (valR_map (𝟙 (Sp K')) _ hB _).trans ((valR_app (𝟙 (Sp K')) (spMap f)
      (fun q _ => hC (Set.mem_univ _)) _).trans ?_)
    rw [Category.id_comp, ← Category.comp_id (spMap f)]
    exact valR_spMap f (𝟙 _) hC _
  rw [c]
  refine (congrArg (· * _) a).trans ?_
  rw [← mul_pow, ← map_mul]
  exact congrArg (fun t => f t ^ n) b.symm
end GlobalTheory.MBLow.BaseChRig
