-- Prove2me | Definitions.hex_7c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedReadingSameMapsBaseReadingAgrees
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedReadingSameMapsBaseReadingAgrees
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T08:31:15.322541+00:00
-- url     : https://prove2.me/theorems/7cf8dd85-4069-5bb6-99f0-22ff2d84d4be
-- title:
--   Moved Reading Same Maps Base Reading Agrees
-- statement:
--   Definitions and structural lemmas for Moved Reading Same Maps Base Reading Agrees, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MovedReadingSameMapsBaseReadingAgrees.lean

import Mathlib
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseLevelRowSideTransport
import Definitions.hex_7e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovedRowLiftDataToFittingStages
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_e4.hex_2c.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_supp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_71.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_laws
import Theorems.hex_0a.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_canon
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_02.hex_bc.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sub
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_59.hex_dc.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sub
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_15.hex_5d.Thm_Formalism_L2_Col_CoordAt_sub
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_55.hex_8f.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_sub
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_ad.hex_a8.Thm_Formalism_L2_Th1_F_EndoZ_T_sub
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_e9.hex_ce.Thm_Formalism_LT_InvIntP_Low_sub
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_4e.hex_42.Thm_GlobalTheory_Glob_PerTie_data
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_JetConj_JetRel_sub
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_9f.hex_a1.Thm_GlobalTheory_Mem_R3_Rw_Mv_cp_exAt
import Theorems.hex_0c.hex_a4.Thm_GlobalTheory_Mem_R3_Rw_Mv_cp_holds
import Theorems.hex_eb.hex_c3.Thm_GlobalTheory_Mem_R3_Rw_Mv_cp_inGeo
import Theorems.hex_f7.hex_15.Thm_GlobalTheory_Mem_R3_Rw_Mv_forcedContentPlaces_eq_transport_sameFiniteGroup
import Theorems.hex_63.hex_91.Thm_GlobalTheory_Mem_R3_Rw_Mv_lawsCore_tr
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_Mem_R3_Tr_toCx3_eq
import Theorems.hex_e5.hex_27.Thm_GlobalTheory_Mem_SRe_SameCar_refl
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_98.hex_34.Thm_GlobalTheory_Mem_Top_ExportAt_congr
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_Mem_Top_LayOfCore_untw
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_00.hex_2c.Thm_GlobalTheory_PrescribedRank_tup_eq
import Theorems.hex_99.hex_fd.Thm_GlobalTheory_Published_IsGoodCMCurve_j_eq
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_Published_IsIntegersLattice_j_eq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
namespace GlobalTheory.Mem.R3.Rw.DivMv
section Gen
variable {D : D7} (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ)
open DivX (md) in

def divBack (X : DivX (GlobalTheory.EX.OB.setDiv D N h)) : DivX D := { X with md := fun S κ p _ la z => { md X S κ p la z with } }
theorem idxDefs_fwd {X : DivX (GlobalTheory.EX.OB.setDiv D N h)} (H : IdxDefs D (divBack N h X)) : IdxDefs (GlobalTheory.EX.OB.setDiv D N h) X :=
  ⟨(by with_unfolding_all exact (H.Ij_def :)), (by with_unfolding_all exact (H.jw_def :))⟩
end Gen
section Amb
variable {D : D7} (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ)
  {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] {X : RowSide D EE}
abbrev JAT (A : FamIn D.what₂.LL G Pl0 T D.R.m) (X : RowSide D EE) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (t : T) (μ : D.what₂.Tup) :
    Type := (Fin (rDim D A P ψ t) → D.what₂.LL) →ₛₗ[D.what₂.embLL] X.Amb μ
def AmbW (A : FamIn D.what₂.LL G Pl0 T D.R.m) (X : RowSide D EE) (a : AmbForm D X) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ)
    (tup : T → D.what₂.Tup) (jA : ∀ t, (Fin (rDim D A P ψ t) → D.what₂.LL) →ₛₗ[D.what₂.embLL] X.Amb (tup t)) : Prop :=
  ∃ J, AmbTie D A X a P ψ tup jA J
theorem AmbW.congr {a : AmbForm D X} {P : Subgroup G} {ψ : P →* D.what₂.LLˣ} {tup : T → D.what₂.Tup}
    {jA : ∀ t, (Fin (rDim D A P ψ t) → D.what₂.LL) →ₛₗ[D.what₂.embLL] X.Amb (tup t)} (H : AmbW A X a P ψ tup jA)
    (tup' : T → D.what₂.Tup) (e : tup' = tup)
    (jA' : ∀ t, (Fin (rDim D A P ψ t) → D.what₂.LL) →ₛₗ[D.what₂.embLL] X.Amb (tup' t)) (ej : HEq jA' jA) : AmbW A X a P ψ tup' jA' := by
  subst e
  obtain rfl := eq_of_heq ej
  exact H
theorem sameOn_congr {K τ ι : Type} {n : τ → ℕ} {m : ι → ℕ} {V : τ → Type} (j : ∀ μ, (Fin (n μ) → K) → V μ) {tup tup' : ι → τ}
    (e : tup' = tup) {k : ∀ s, (Fin (m s) → K) → V (tup s)} {k' : ∀ s, (Fin (m s) → K) → V (tup' s)} (ek : HEq k' k)
    (H : ∀ s, SameOn (j (tup s)) (k s)) (s : ι) : SameOn (j (tup' s)) (k' s) := by
  subst e
  obtain rfl := eq_of_heq ek
  exact H s
theorem heq_map {τ ι : Type} {P Q : ι → τ → Type} (φ : ∀ s μ, P s μ → Q s μ) {tup tup' : ι → τ} (e : tup' = tup)
    {k : ∀ s, P s (tup s)} {k' : ∀ s, P s (tup' s)} (ek : HEq k' k) :
    HEq (fun s => φ s (tup' s) (k' s)) fun s => φ s (tup s) (k s) := by
  subst e
  obtain rfl := eq_of_heq ek
  exact HEq.rfl
end Amb
section Mj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
abbrev JwT (F : Face3 D A3) (X : Cx.CxData A3.fam3.amb3) : Type :=
  ∀ i : Fin D.R.m, (Fin ((X.data F.cr false).dW i) → D.what₂.LL) →ₛₗ[D.what₂.embLL] D.what₂.Mj ((i : ℕ) + 1)
def MjW (F : Face3 D A3) (Xd : DivX D) (X : Cx.CxData A3.fam3.amb3) (jW : JwT F X) : Prop :=
  ∃ J : MjHIds D A3.A Xd (A3.indefDown (P := F.P0) (ψ := F.ψ0) (Zs := X.zs) (X.data F.cr false)),
    MjHTie D A3.A Xd (A3.indefDown (P := F.P0) (ψ := F.ψ0) (Zs := X.zs) (X.data F.cr false)) jW J
theorem MjW.congr {F : Face3 D A3} {Xd : DivX D} {X X' : Cx.CxData A3.fam3.amb3} (e : X = X') {jW : JwT F X} {jW' : JwT F X'}
    (ej : HEq jW' jW) : MjW F Xd X jW ↔ MjW F Xd X' jW' := by
  subst e
  obtain rfl := eq_of_heq ej
  exact Iff.rfl
end Mj
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl}
  (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ)
def sameG : SameGrp (B := B) (C := w.C) Z (Db.setDivZ Z N h) :=
  SameGrp.ofN Z.N Z.V (Db.setDivZ Z N h).V Z.S Z.S Z.G Z.G
def datMv {hX : B.fields.Ok} (z : Dat (w.st Z) w.I hX T Wt) : Dat (w.st (Db.setDivZ Z N h)) w.I hX T Wt :=
  (by with_unfolding_all exact ((Mv.cpDat (a := Z) (Db.setDivZ Z N h) (sameG N h) z) :))
def p0Mv (p0 : BaseLevelRowSide (w.D Z)) : BaseLevelRowSide (w.D (Db.setDivZ Z N h)) := (by with_unfolding_all exact ((⟨GlobalTheory.EX.OB.sideTr N h p0.s⟩ : BaseLevelRowSide (GlobalTheory.EX.OB.setDiv (w.D Z) N h)) :))
section Ties
variable {hX : B.fields.Ok} (z : Dat (w.st Z) w.I hX T Wt)
def cxMv : Cx.CxData (famR (w.st Z) w.I hX (usedOf w.I T Wt) z.Xg z.tr).fam3.amb3 :=
  (by with_unfolding_all exact (((datMv N h z).R.toCx3 (datMv N h z).F) :))
theorem cxMv_eq : z.R.toCx3 z.F = cxMv N h z := (by with_unfolding_all exact ((toCx3_eq (a := Z) (Db.setDivZ Z N h) (iK := z.alg) z.R z.F) :))
set_option maxHeartbeats 2000000 in

theorem mjW_back {X : DivX (w.D (Db.setDivZ Z N h))} {jW : JwT (datMv N h z).F ((datMv N h z).R.toCx3 (datMv N h z).F)}
    (H : MjW (datMv N h z).F X ((datMv N h z).R.toCx3 (datMv N h z).F) jW) :
    MjW z.F ((@divBack (@ColW.D B f T w Z) N h X)) (cxMv N h z) ((jW)) := by
  obtain ⟨J, HJ⟩ := H
  exact ⟨⟨(by with_unfolding_all exact (J.eW :))⟩, ⟨(by with_unfolding_all exact (HJ.j_eq :)), (by with_unfolding_all exact (HJ.hlat :))⟩⟩
end Ties
section Rows
variable {p0 : BaseLevelRowSide (w.D Z)} (t : RowsT K w Z Wt p0)
structure ReadSame (Y : Read (datMv N h t.r.z).R.toRealDat (datMv N h t.r.z).F.lv2 ((by exact p0Mv N h p0)))
    (L : ReadL (datMv N h t.r.z).R (datMv N h t.r.z).F ((by exact p0Mv N h p0)) Y) : Prop where
  tup : HEq Y.tup t.r.Y.tup
  tupT : HEq Y.tupT t.r.Y.tupT
  PY : HEq Y.PY.ψ t.r.Y.PY.ψ
  PW : HEq (fun i => (Y.PW i).ψ) fun i => (t.r.Y.PW i).ψ
  rep : HEq (fun π => principalLevelFrame.rowRepR (datMv N h t.r.z).R.θ (Y.eFT π)) fun π => principalLevelFrame.rowRepR t.r.z.R.θ (t.r.Y.eFT π)
  jE : HEq (fun x => (Y.Ish.jE x).1) fun x => (t.r.Y.Ish.jE x).1
  heq_eigen_embedding_zero : HEq (fun x => (Y.Iz.jE x).1) fun x => (t.r.Y.Iz.jE x).1
  eE : HEq Y.eE t.r.Y.eE
  jA : HEq Y.jA t.r.Y.jA
  jA0 : HEq Y.jA0 t.r.Y.jA0
  eMt : HEq Y.eMt t.r.Y.eMt
  eW : HEq Y.mj.eW t.r.Y.mj.eW
  jW : HEq L.jW t.r.Z.jW
  eRR : HEq L.eRR t.r.Z.eRR
  eRR0 : HEq L.eRR0 t.r.Z.eRR0
variable {N h t} {Y : Read (datMv N h t.r.z).R.toRealDat (datMv N h t.r.z).F.lv2 ((by with_unfolding_all exact ((p0Mv N h p0) :)))}
    {L : ReadL (datMv N h t.r.z).R (datMv N h t.r.z).F ((by with_unfolding_all exact ((p0Mv N h p0) :))) Y}
theorem ReadSame.tup_eq (s : ReadSame N h t Y L) : ((by exact Y.tup) : type_of% t.r.Y.tup) = t.r.Y.tup := eq_of_heq ((by exact s.tup))
set_option maxHeartbeats 2000000 in

theorem ReadSame.mj_back (s : ReadSame N h t Y L) {X : DivX (w.D (Db.setDivZ Z N h))} (H : MjAre L ((X))) :
    MjAre t.r.Z ((@divBack (@ColW.D B f T w Z) N h X)) :=
  (by with_unfolding_all exact (((MjW.congr (F := t.r.z.F) (Xd := ((divBack (D := w.D Z) N h ((by with_unfolding_all exact (X :)))))) (cxMv_eq N h t.r.z) (jW := (t.r.Z.jW))
    (jW' := (L.jW)) ((s.jW))).2
    (((mjW_back N h t.r.z (X := X) (jW := (by with_unfolding_all exact (L.jW :))) ((by with_unfolding_all exact (H :))))))) : _))
set_option maxHeartbeats 2000000 in

def ReadSame.rowsAre (s : ReadSame N h t Y L) :
    R3.RowsAre (w.st (Db.setDivZ Z N h)) w.I t.hX T Wt (Equiv.refl _) (p0Mv N h p0) where
  z := datMv N h t.r.z
  intersectionNumber_baseChange := (by with_unfolding_all exact ((Mv.cp_holds (a := Z) (Db.setDivZ Z N h) (sameG N h) t.r.z t.r.intersectionNumber_baseChange) :))
  Y := (by with_unfolding_all exact (Y :))
  Z := (by with_unfolding_all exact (L :))
  tup_ix u := (by with_unfolding_all exact (((congrFun s.tup_eq u).trans (t.r.tup_ix u)) :))
set_option maxHeartbeats 2000000 in

def ReadSame.what₂ (s : ReadSame N h t Y L) : RowsT K w (Db.setDivZ Z N h) Wt (p0Mv N h p0) where
  hX := t.hX
  r := s.rowsAre
  exAt := (by with_unfolding_all exact ((Mv.cp_exAt (a := Z) (Db.setDivZ Z N h) (sameG N h) t.r.z t.exAt) :))
  inGeo := (by with_unfolding_all exact ((Mv.cp_inGeo (a := Z) (Db.setDivZ Z N h) (sameG N h) t.r.z t.inGeo) :))
  grpAt := ⟨(by with_unfolding_all exact (t.grpAt.pl :)), (by with_unfolding_all exact (t.grpAt.idem :)), (by with_unfolding_all exact (t.grpAt.cen :))⟩
  grp := t.grp
  mu := ⟨t.mu.inj, t.mu.range, t.mu.mu0, t.mu.star, t.mu.star', t.mu.tw, t.mu.on, t.mu.off, t.mu.sub, t.mu.supp⟩
  exact := (by with_unfolding_all exact ((t.exact.trans (Mv.forcedContentPlaces_eq_transport_sameFiniteGroup (a := Z) (Db.setDivZ Z N h) (sameG N h) t.r.z (((F0K K.s (w.D Z))))).symm) : _))
  untw := (by with_unfolding_all exact (t.untw :))
  emt0 := (by with_unfolding_all exact (t.emt0 :))
  emt := (by with_unfolding_all exact (t.emt :))
  etaF := (by with_unfolding_all exact (t.etaF :))
  rowInt := ⟨(by with_unfolding_all exact (t.rowInt.ref :)), (by with_unfolding_all exact (t.rowInt.tw :))⟩
  idx X H := (by with_unfolding_all exact ((idxDefs_fwd (D := w.D Z) N h (X := (X)) (((t.idx _ (s.mj_back (X := (by with_unfolding_all exact (X :))) ((by with_unfolding_all exact (H :)))))))) : _))
variable (N h t) in
set_option maxHeartbeats 2000000 in

def allMv (x : RXs t) :
    AllT (w.st (Db.setDivZ Z N h)).toD7 (famR (w.st (Db.setDivZ Z N h)) w.I t.hX Set.univ t.r.z.Xg t.r.z.tr).A (lev0 w.I) (chr0 w.I)
      (lev1 w.I) (chr1 w.I) (p0Mv N h p0) (tAll w.I) (((datMv N h t.r.z).R.eG.trans (datMv N h t.r.z).cG)) where
  jA := (by with_unfolding_all exact (x.all.jA :))
  jA0 := (by with_unfolding_all exact (x.all.jA0 :))
  eMt := (by with_unfolding_all exact (x.all.eMt :))
  formsA := (by with_unfolding_all exact (x.all.formsA :))
  latA := (by with_unfolding_all exact (x.all.latA :))
  formsAtBottomLevel := (by with_unfolding_all exact (x.all.formsAtBottomLevel :))
  latA0 := (by with_unfolding_all exact (x.all.latA0 :))
  formsL := (by with_unfolding_all exact (x.all.formsL :))
  latL := (by with_unfolding_all exact (x.all.latL :))
  cen := (by with_unfolding_all exact (x.all.cen :))
set_option maxHeartbeats 2000000 in

theorem ReadSame.jA_use (s : ReadSame N h t Y L) (x : RXs t) (u) :
    SameOn (x.all.jA (((by exact Y.tup) : type_of% t.r.Y.tup) u)) (((by exact Y.jA) : ∀ u, (Fin (rDim (w.st Z).toD7
      (famR (w.st Z) w.I t.hX (usedOf w.I T Wt) t.r.z.Xg t.r.z.tr).A t.r.z.F.P1 t.r.z.F.ψ1 u) → (w.st Z).toD7.what₂.LL) →ₛₗ[(w.st Z).toD7.what₂.embLL]
        (w.st Z).toD7.what₂.Amb (((by exact Y.tup) : type_of% t.r.Y.tup) u)) u) :=
  sameOn_congr (fun μ => x.all.jA μ) s.tup_eq (k := fun u => t.r.Y.jA u)
    (heq_map (P := fun u μ => (Fin (rDim (w.st Z).toD7
      (famR (w.st Z) w.I t.hX (usedOf w.I T Wt) t.r.z.Xg t.r.z.tr).A t.r.z.F.P1 t.r.z.F.ψ1 u) → (w.st Z).toD7.what₂.LL) →ₛₗ[(w.st Z).toD7.what₂.embLL]
        (w.st Z).toD7.what₂.Amb μ) (fun _ _ j => (j : _ → _)) s.tup_eq ((by with_unfolding_all exact (s.jA :)))) x.jA_use u
set_option maxHeartbeats 2000000 in

theorem ReadSame.movedReadingSameMaps_baseReading_agrees (s : ReadSame N h t Y L) (x : RXs t) (u) :
    SameOn (x.all.jA0 (((by exact Y.tup) : type_of% t.r.Y.tup) u)) (((by exact Y.jA0) : ∀ u, JAT (D := (w.st Z).toD7)
      (famR (w.st Z) w.I t.hX (usedOf w.I T Wt) t.r.z.Xg t.r.z.tr).A p0.s t.r.z.F.P0 t.r.z.F.ψ0 u (((by exact Y.tup) : type_of% t.r.Y.tup) u)) u) :=
  sameOn_congr (fun μ => x.all.jA0 μ) s.tup_eq (k := fun u => t.r.Y.jA0 u)
    (heq_map (P := fun u μ => JAT (D := (w.st Z).toD7)
      (famR (w.st Z) w.I t.hX (usedOf w.I T Wt) t.r.z.Xg t.r.z.tr).A p0.s t.r.z.F.P0 t.r.z.F.ψ0 u μ) (fun _ _ j => (j : _ → _)) s.tup_eq ((by with_unfolding_all exact (s.jA0 :)))) x.movedReadingSameMaps_baseReading_agrees u
abbrev EMtT (t : RowsT K w Z Wt p0) (i : Fin (w.st Z).toD7.R.m) (u : TupU w.I (usedOf w.I T Wt)) (μ : (w.st Z).toD7.what₂.Tup) : Type :=
  (Fin (lDim (w.st Z).toD7 (famR (w.st Z) w.I t.hX (usedOf w.I T Wt) t.r.z.Xg t.r.z.tr).A t.r.z.F.P0 t.r.z.F.ψ0 i u) → (w.st Z).toD7.what₂.LL) ≃ₗ[(w.st Z).toD7.what₂.LL]
    (w.st Z).toD7.what₂.MtL μ ((i : ℕ) + 1)
theorem eMt_heq (t : RowsT K w Z Wt p0) {tup tup' : TupU w.I (usedOf w.I T Wt) → (w.st Z).toD7.what₂.Tup} (e : tup' = tup)
    {k : ∀ i u, EMtT t i u (tup u)} {k' : ∀ i u, EMtT t i u (tup' u)} (ek : HEq k' k) (i) : HEq (k' i) (k i) := by
  subst e
  obtain rfl := eq_of_heq ek
  exact HEq.rfl
set_option maxHeartbeats 2000000 in

theorem ReadSame.eMt_use (s : ReadSame N h t Y L) (x : RXs t) (i : Fin (w.st Z).toD7.R.m) (u) :
    SameOn (x.all.eMt i (((by exact Y.tup) : type_of% t.r.Y.tup) u))
      (((by exact Y.eMt) : ∀ i u, EMtT t i u (((by exact Y.tup) : type_of% t.r.Y.tup) u)) i u) :=
  sameOn_congr (fun μ => x.all.eMt i μ) s.tup_eq (k := fun u => t.r.Y.eMt i u)
    (heq_map (P := fun u μ => EMtT t i u μ) (fun _ _ j => (j : _ → _)) s.tup_eq
      (eMt_heq t s.tup_eq (k := t.r.Y.eMt) (k' := (by with_unfolding_all exact (Y.eMt :))) ((by with_unfolding_all exact (s.eMt :))) i)) (x.eMt_use i) u
set_option maxHeartbeats 4000000 in

def ReadSame.rxs (s : ReadSame N h t Y L) (x : RXs t) : RXs s.what₂ where
  all := (by with_unfolding_all exact ((allMv N h t x) :))
  jA_use := (by with_unfolding_all exact ((s.jA_use x) :))
  movedReadingSameMaps_baseReading_agrees := (by with_unfolding_all exact ((s.movedReadingSameMaps_baseReading_agrees x) :))
  eMt_use := (by with_unfolding_all exact ((s.eMt_use x) :))
  e := (by with_unfolding_all exact (x.e :))
  eMt0 := (by with_unfolding_all exact (x.eMt0 :))
  eMtTw := (by with_unfolding_all exact (x.eMtTw :))
  crd := (by with_unfolding_all exact (x.crd :))
  io := (by with_unfolding_all exact (x.io :))
  sha := (by with_unfolding_all exact (x.sha :))
  laws := (by with_unfolding_all exact ((Mv.lawsCore_tr (a := Z) (Db.setDivZ Z N h) x.laws) :))
  canon := (by with_unfolding_all exact (x.canon :))
  rank := (by with_unfolding_all exact (x.rank :))
  pb := (by with_unfolding_all exact (x.pb :))
  std := (by set_option backward.isDefEq.lazyWhnfCore false in with_unfolding_all exact x.std)
end Rows
end GlobalTheory.Mem.R3.Rw.DivMv
end

set_option allowUnsafeReducibility true in
attribute [local instance_reducible] GlobalTheory.Mem.R3.Rw.DivMv.idxDefs_fwd GlobalTheory.Mem.R3.Rw.DivMv.AmbW.congr GlobalTheory.Mem.R3.Rw.DivMv.sameOn_congr GlobalTheory.Mem.R3.Rw.DivMv.heq_map GlobalTheory.Mem.R3.Rw.DivMv.MjW.congr GlobalTheory.Mem.R3.Rw.DivMv.cxMv_eq GlobalTheory.Mem.R3.Rw.DivMv.mjW_back GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.tup_eq GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.mj_back GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.jA_use GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.movedReadingSameMaps_baseReading_agrees GlobalTheory.Mem.R3.Rw.DivMv.eMt_heq GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.eMt_use GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.tup GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.tupT GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.PY GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.PW GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.rep GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.jE GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.heq_eigen_embedding_zero GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.eE GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.jA GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.jA0 GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.eMt GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.eW GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.jW GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.eRR GlobalTheory.Mem.R3.Rw.DivMv.ReadSame.eRR0


