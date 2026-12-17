-- Prove2me | Definitions.hex_bd.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:33:39.041363+00:00
-- url     : https://prove2.me/theorems/bda2460c-46bd-5b19-afa0-e346b876b3fe
-- title:
--   Tautological Flag Exists
-- statement:
--   Definitions and structural lemmas for Tautological Flag Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalFlagExists.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_76.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFlAlt
import Definitions.hex_7f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GLColumnsIsFrameStatement
import Definitions.hex_db.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFlagCellFrameStatement
import Definitions.hex_fb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokernelSubbundleIsVBStatement
import Definitions.hex_af.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFlagLastInclIsIsoStatement
import Definitions.hex_e4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFlagFrameSpecialize
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_24.hex_7e.Thm_GlobalTheory_FlagZ_Univ_step_incl
import Theorems.hex_71.hex_f7.Thm_GlobalTheory_FlagZ_exists_mem_range_cell
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ae.hex_6b.Thm_GlobalTheory_T_GL_columns_isFrame
import Theorems.hex_dd.hex_ef.Thm_GlobalTheory_T_cokernel_subbundle_isVB
import Theorems.hex_21.hex_79.Thm_GlobalTheory_T_universal_flag_cell_frame
import Theorems.hex_50.hex_da.Thm_GlobalTheory_T_universal_flag_last_incl_isIso
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ.TautCell
open GlobalTheory.VB
variable (ι : Type) [Fintype ι] (N : ℕ)
theorem mem_cellU_exists (y : Fl ι N) : ∃ w : ι → Equiv.Perm (Fin N), y ∈ cellU w := by
  obtain ⟨w, x, hx⟩ := GlobalTheory.FlagZ.exists_mem_range_cell _ _ _ (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd y
  exact ⟨w, ⟨x, trivial, hx⟩⟩
theorem isVB_F (τ : ι) (l : Fin (N + 1)) : IsVB (Univ.F ι N τ l) l := fun y => by
  obtain ⟨w, hw⟩ := mem_cellU_exists ι N y
  obtain ⟨e, he, -⟩ := GlobalTheory.T.universal_flag_cell_frame ι N w τ l
  exact ⟨_, e, hw, he⟩
theorem isSubbundle_incl (τ : ι) (l : Fin (N + 1)) : IsSubbundle (Univ.incl ι N τ l) := by
  have hc := GlobalTheory.T.cokernel_subbundle_isVB (Fl ι N) _ _ (Univ.sub ι N τ l).incl N l l.is_le inferInstance fun y => by
    obtain ⟨w, hw⟩ := mem_cellU_exists ι N y
    obtain ⟨e, he, hi⟩ := GlobalTheory.T.universal_flag_cell_frame ι N w τ l
    exact ⟨cellU w, colU w τ, e, hw, GlobalTheory.T.GL_columns_isFrame N _ _ (cellMat w τ), he, hi⟩
  exact ⟨inferInstanceAs (Mono ((Univ.sub ι N τ l).incl ≫ (Univ.freeIso ι N).inv)), N - l,
    hc.of_iso (cokernelCompIsIso _ _).symm⟩
def tautFlag (τ : ι) : Vert.Flag ((Scheme.Modules.pullback (flStr ι N)).obj (GlobalTheory.FlagZ.Taut.stdE N)) N where
  F := Univ.F ι N τ
  ι := Univ.incl ι N τ
  isSubbundle := isSubbundle_incl ι N τ
  isVB := isVB_F ι N τ
  step := Univ.step ι N τ
  step_ι := Univ.step_incl ι N τ
  isIso_last := GlobalTheory.T.universal_flag_last_incl_isIso ι N τ
end GlobalTheory.FlagZ.TautCell
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical


