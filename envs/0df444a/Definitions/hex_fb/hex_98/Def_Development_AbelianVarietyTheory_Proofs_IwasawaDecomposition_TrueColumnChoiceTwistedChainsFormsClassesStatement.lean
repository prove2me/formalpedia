-- Prove2me | Definitions.hex_fb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceTwistedChainsFormsClassesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceTwistedChainsFormsClassesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T08:06:21.752294+00:00
-- url     : https://prove2.me/theorems/fb9816d6-a5cd-5f57-9a4c-6ed640d57aad
-- title:
--   True Column Choice Twisted Chains Forms Classes Statement
-- statement:
--   Definitions and structural lemmas for True Column Choice Twisted Chains Forms Classes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueColumnChoiceTwistedChainsFormsClassesStatement.lean

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartsTupleTrivQ
import Definitions.hex_e1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLastStepTwistBasePointStatement
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnChartsStatement
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_70.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClassMapAboveLastStepStatement
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPlacesPrimeToLevelAndTypePrimesStatement
import Definitions.hex_c1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotTwistPlaceReferenceTupleStatement
import Definitions.hex_96.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelfStatement
import Definitions.hex_1e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroFormsIdentificationReferenceTupleEqSelfStatement
import Definitions.hex_86.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoStabTrivial
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepQOfReindex
import Definitions.hex_66.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPenultimateLevelCouplingCosetsStatement
import Definitions.hex_fd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlacesStatement
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
import Theorems.hex_49.hex_fd.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_le
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4f.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_chiJ_eq
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_b0.hex_cb.Thm_Formalism_GM_ProgressionMeanBounds_swap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_14.hex_ee.Thm_Formalism_L2_Th1_H_TripleData_swap
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_d8.hex_53.Thm_Formalism_LT_LTL_uniq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_84.hex_82.Thm_GlobalTheory_ChartQ_chartTie_toQ
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_45.hex_69.Thm_GlobalTheory_Mem_Col2_MemChart_mem_baseLb
import Theorems.hex_28.hex_6c.Thm_GlobalTheory_Mem_Col2_MetricTie_ipV_norm_tie
import Theorems.hex_10.hex_30.Thm_GlobalTheory_Mem_Col2_Reside_mem_baseLb
import Theorems.hex_dc.hex_6f.Thm_GlobalTheory_Mem_Col2_Reside_swapLaws
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_09.hex_ed.Thm_GlobalTheory_T_diamondOperators_on_charts
import Theorems.hex_5d.hex_12.Thm_GlobalTheory_T_hermitianChart_complex_rational_integral_forms
import Theorems.hex_b3.hex_1b.Thm_GlobalTheory_T_stepZeroFormsIdentification_referenceTuple_eq_self
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_4d.hex_51.Thm_GlobalTheory_TwU_KapLawLt_stab
import Theorems.hex_a5.hex_fb.Thm_GlobalTheory_UltrametricLineBounds_sub_le
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_d8.hex_27.Thm_PI_StabSplit_Alg_uniq
import Theorems.hex_1f.hex_aa.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_Q_iff
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain
import Theorems.hex_d8.hex_04.Thm_PI_UnitaryGroupMassFormula_UsCost_offK
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TC
open scoped TensorProduct
section
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
set_option maxHeartbeats 4000000 in

structure TwStep (H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)) (F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u))
    (Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (u : B.Word) (a : I.ι) (i : ℕ) where
  Ch : Type
  fin : Finite Ch
  chOf : (I.stp u a i).Cl → Ch
  gOf : Ch → H.Ch u i
  K : ∀ (_ : 1 ≤ i) (hm : i ≤ B.R.m) (β : Ch), LevelChart (I.rec7 l Z) (B.T u) (badQ (I.rec7 l Z) Q) i hm
    (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hm (I.latAt u a i c.1))
  reads : ∀ h1 hm, I.ReadsK l Z u a i hm chOf (K h1 hm)
  readsQ : ∀ h1 hm, i + 1 ≤ B.R.m → ∃ k : Ch → GA B (B.R.N i), I.Reads u a i chOf (fun β => (K h1 hm β).lev.Lb) (fun β => (K h1 hm β).lev.U)
    (fun β => (K h1 hm β).lev.chi) (fun c => ((K h1 hm (chOf c)).y ⟨c, rfl⟩).1) (fun c s => ((K h1 hm (chOf c)).stabI ⟨c, rfl⟩ s).1) k ∧
      ∀ β (v : HeightOneSpectrum (𝓞 B.host.F)), I.UnderQ a v → bc (prV (E := B.host.E) v) (k β) = 1
  fk : ∀ h1 hm β, FunKilled (K h1 hm β).lev (X.piT u)
  lev : ∀ (_ : 1 ≤ i) (_ : i ≤ B.R.m) (_ : Ch),
    Formalism.L2.Herm.StepLevelQ (I.rec7 l Z).sp.cm ((I.rec7 l Z).sp.X i) (I.rec7 l Z).host.g (B.T u) B.R.f Q
  cls : ∀ h1 hm β, Formalism.L2.Herm.ClassTie (I.rec7 l Z).sp.cm ((I.rec7 l Z).sp.X i) (lev h1 hm β).Lb (lev h1 hm β).U
    (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1) (fun c => I.latAt u a i c.1)
  car : ∀ h1 hm β, SameCar (rankN (I.rec7 l Z) i hm) (lev h1 hm β).Lb (K h1 hm β).lev.Lb (lev h1 hm β).Uloc (K h1 hm β).lev.Uloc
    (lev h1 hm β).U (K h1 hm β).lev.U (fun c => ((cls h1 hm β).y c).1) (fun c => ((K h1 hm β).y c).1)
    (fun c s => ((cls h1 hm β).stabI c s).1) (fun c s => ((K h1 hm β).stabI c s).1)
  offU : ∀ h1 hm β v, v ∉ Q → (lev h1 hm β).Uloc v = (H.lev u i h1 hm (gOf β)).Uloc v
  offL : ∀ h1 hm β, (lev h1 hm β).Lb = (H.lev u i h1 hm (gOf β)).Lb
  offK : ∀ h1 (h2 : i + 1 ≤ B.R.m) β v, v ∉ Q → (K h1 (le_of_succ_m h2) β).lev.Uloc v = ((F u).ch i h1 h2 (gOf β)).lev.Uloc v
  uniq : i = B.R.m → Nonempty (Unique Ch)
  chiFin : a ≠ I.mu0 → ∀ h1 hm β, ∃ n : ℕ, 0 < n ∧ ∀ κ, (K h1 hm β).lev.chi κ ^ n = 1
  chiC : ∀ h1 (h2 : i + 1 ≤ B.R.m) β (κ : (K h1 (le_of_succ_m h2) β).lev.U) (κ' : ((F u).ch i h1 h2 (gOf β)).lev.U), κ.1 = κ'.1 →
    (∀ v ∈ Q, bc (prV (E := (I.rec7 l Z).host.E) v) κ.1 = 1) → (K h1 (le_of_succ_m h2) β).lev.chi κ = ((F u).ch i h1 h2 (gOf β)).lev.chi κ'
variable {I l Z}
theorem swap_ex (hok : I.Ok) (pins : TC.Pins B X) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
    {Ch : Type} {chOf : (I.stp u a i).Cl → Ch}
    (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1)
      (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1)))
    (hK : I.ReadsK l Z u a i hi chOf K) (β : Ch) :
    ∃ Kr, ∃ hl : GlobalTheory.Mem.Col2.Reside.SwapLaws (K β).lev Kr, FunKilled (GlobalTheory.Mem.Col2.Reside.swap (K β).lev Kr hl) (X.piT u) := by
  have hPr := l.pr
  have hX := GlobalTheory.Mem.FieldsLaws.fields_ok B
  haveI : NeZero (B.R.N i) := ⟨(B.R.N_pos i).ne'⟩
  obtain ⟨-, -, -, hc⟩ := TC.spaces_in_coordinates I hok pins l Z
  obtain ⟨hgr, -, -⟩ := hc i hi
  have hB := basePi_of_ok hX hPr u
  have hLb : (K β).lev.Lb = baseLb B.fields.E (B.R.N i) ((B.primes X).vT u) := by
    obtain ⟨k, hk⟩ := hK
    ext x
    exact (hk.lb β x).trans (GlobalTheory.Mem.Col2.Reside.mem_baseLb hPr u _ x).symm
  exact ⟨_, GlobalTheory.Mem.Col2.Reside.swapLaws B.sp.cm hB (hPr.T_prime u) (hPr.piT_norm u) (rls_vT_iff hX hPr u)
    (fun P hP => hPr.vT_norm u P hP) hgr (K β).lev hLb⟩
def killK (hok : I.Ok) (pins : TC.Pins B X) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
    {Ch : Type} {chOf : (I.stp u a i).Cl → Ch}
    (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1)
      (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1)))
    (hK : I.ReadsK l Z u a i hi chOf K) (β : Ch) :
    LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1)
      (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1)) :=
  { K β with lev := GlobalTheory.Mem.Col2.Reside.swap (K β).lev _ (swap_ex hok pins u a i hi K hK β).choose_spec.choose }
def twStep_mk (hok : I.Ok) (pins : TC.Pins B X) {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)} {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
    {Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))} (u : B.Word) (a : I.ι) (i : ℕ) (h1i : 1 ≤ i) (hmi : i ≤ B.R.m)
    (hQ : ∀ v ∈ Q, ((B.T u : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal ∧ ∀ j, (((I.rec7 l Z).host.g j : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal)
    (Ch : Type) (fin : Finite Ch) (chOf : (I.stp u a i).Cl → Ch) (g : Ch → H.Ch u i)
    (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) (badQ (I.rec7 l Z) Q) i hmi
      (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hmi (I.latAt u a i c.1)))
    (hr : I.ReadsK l Z u a i hmi chOf K)
    (hrQ : i + 1 ≤ B.R.m → ∃ k : Ch → GA B (B.R.N i), I.Reads u a i chOf (fun β => (K β).lev.Lb) (fun β => (K β).lev.U)
    (fun β => (K β).lev.chi) (fun c => ((K (chOf c)).y ⟨c, rfl⟩).1) (fun c s => ((K (chOf c)).stabI ⟨c, rfl⟩ s).1) k ∧
      ∀ β (v : HeightOneSpectrum (𝓞 B.host.F)), I.UnderQ a v → bc (prV (E := B.host.E) v) (k β) = 1)
    (hLb : ∀ β, (K β).lev.Lb = reL (rankN (I.rec7 l Z) i hmi) (H.lev u i h1i hmi (g β)).Lb)
    (hU : ∀ β v, v ∉ Q → (K β).lev.Uloc v = ((H.lev u i h1i hmi (g β)).Uloc v).map (reGL (rankN (I.rec7 l Z) i hmi) _).toMonoidHom)
    (hK : ∀ h1 (h2 : i + 1 ≤ B.R.m) β v, v ∉ Q → (K β).lev.Uloc v = ((F u).ch i h1 h2 (g β)).lev.Uloc v)
    (hu : i = B.R.m → Nonempty (Unique Ch))
    (hF : a ≠ I.mu0 → ∀ β, ∃ n : ℕ, 0 < n ∧ ∀ κ, (K β).lev.chi κ ^ n = 1)
    (hC : ∀ h1 (h2 : i + 1 ≤ B.R.m) β (κ : (K β).lev.U) (κ' : ((F u).ch i h1 h2 (g β)).lev.U), κ.1 = κ'.1 →
      (∀ v ∈ Q, bc (prV (E := (I.rec7 l Z).host.E) v) κ.1 = 1) → (K β).lev.chi κ = ((F u).ch i h1 h2 (g β)).lev.chi κ') :
    TwStep I l Z H F Q u a i :=
  have hx := fun β => GlobalTheory.ChartQ.chartTie_toQ Q hmi _ _ (killK hok pins u a i hmi K hr β) (H.lev u i h1i hmi (g β)) hQ (hLb β) (hU β)
  { Ch := Ch, fin := fin, chOf := chOf, gOf := g, K := fun _ _ => killK hok pins u a i hmi K hr, reads := fun _ _ => hr, readsQ := fun _ _ => hrQ,
    fk := fun _ _ β => (swap_ex hok pins u a i hmi K hr β).choose_spec.choose_spec, lev := fun _ _ β => (hx β).choose,
    cls := fun _ _ β => (hx β).choose_spec.choose, car := fun _ _ β => (hx β).choose_spec.choose_spec.2,
    offU := fun _ _ β v hv => by
      have h1 : (K β).lev.Uloc v = _ := (hx β).choose_spec.choose_spec.2.Uloc_eq v
      rw [hU β v hv] at h1
      exact Subgroup.map_injective (reGL (rankN (I.rec7 l Z) i hmi) _).injective h1.symm,
    offL := fun _ _ β => (hx β).choose_spec.choose_spec.1, offK := hK, uniq := hu,
    chiFin := fun h _ _ => hF h, chiC := hC }
structure TopP {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)} {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
    {Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))} {u : B.Word} {a : I.ι} (S : TwStep I l Z H F Q u a B.R.m) : Prop where
  chiM : ∀ h1 β (κ : (S.K h1 le_rfl β).lev.U) (κ' : ((F u).cls B.R.m le_rfl (Or.inr rfl)).lev.U), κ.1 = κ'.1 →
    (∀ v ∈ Q, bc (prV (E := (I.rec7 l Z).host.E) v) κ.1 = 1) → (S.K h1 le_rfl β).lev.chi κ = ((F u).cls B.R.m le_rfl (Or.inr rfl)).lev.chi κ'
  top : a ≠ I.mu0 → ∀ h1 β, I.TopBase l Z u a (S.K h1 le_rfl β).lev.U fun c => ((S.K h1 le_rfl (S.chOf c)).y ⟨c, rfl⟩).1
  topk : a ≠ I.mu0 → ∀ h1, ∃ k, I.Reads u a B.R.m S.chOf (fun β => (S.K h1 le_rfl β).lev.Lb) (fun β => (S.K h1 le_rfl β).lev.U)
    (fun β => (S.K h1 le_rfl β).lev.chi) (fun c => ((S.K h1 le_rfl (S.chOf c)).y ⟨c, rfl⟩).1)
    (fun c s => ((S.K h1 le_rfl (S.chOf c)).stabI ⟨c, rfl⟩ s).1) k ∧
      ∀ β (d : XPt (B.primes X) B.R I.sel (I.tup a)) (g' : GA B (B.R.N B.R.m - 1)) (g : GA B (B.R.N B.R.m)), PtOf g' d →
        IsExt (I.rec7 l Z) (z0 X u) (inclE (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F)) g'.1 g.1 →
        PtOf (g * k β) (tilF I.sel (I.tup a) u d)
set_option maxHeartbeats 8000000 in

structure TwPack (H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)) (F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u))
    (Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (u : B.Word) (a : I.ι) where
  St : ∀ i, TwStep I l Z H F Q u a i
  top : TopP (St B.R.m)
  J : TwLevJ I l Z F Q u a (St (B.R.m - 1)).chOf (fun β => (St (B.R.m - 1)).K (by have := B.R.two_le_m; omega) (Nat.sub_le _ _) β)
  off : ∀ (κ : J.levJ.U) (κ' : (F u).levJ.U), κ'.1 = reGL (rankN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) _ κ.1 →
    (∀ v ∈ Q, bc (prV (E := (I.rec7 l Z).host.E) v) κ.1 = 1) → J.chiJ κ = (F u).levJ.chi κ'
theorem reL_inj {a b : ℕ} (h : a = b) {E : Type} [Field E] [NumberField E] {L L' : Submodule (𝓞 E) (Fin a → E)}
    (e : reL h L = reL h L') : L = L' :=
  Submodule.map_injective_of_injective (f := (reV h E : (Fin a → E) →ₗ[E] (Fin b → E)).restrictScalars (𝓞 E)) (reV h E).injective e
def stab0Equiv (u : B.Word) (a : I.ι) (c : (I.stp u I.mu0 0).Cl) (c' : (I.stp u a 0).Cl) : (I.stp u I.mu0 0).Stab c ≃* (I.stp u a 0).Stab c' :=
  have h0 : Subsingleton ((I.stp u I.mu0 0).Stab c) := ⟨fun x y => Subtype.ext
    (((l.lev u I.mu0).free0 c.1 x.1 _ x.2).trans ((l.lev u I.mu0).free0 c.1 y.1 _ y.2).symm)⟩
  have h1 : Subsingleton ((I.stp u a 0).Stab c') := ⟨fun x y => Subtype.ext
    (((l.lev u a).free0 c'.1 x.1 _ x.2).trans ((l.lev u a).free0 c'.1 y.1 _ y.2).symm)⟩
  { toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _ }
set_option maxHeartbeats 4000000 in

def twT {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)} {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
    {inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop}
    (Q : I.ι → Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (hQ : ∀ a v, v ∈ Q a ↔ inQ a v)
    (p : ∀ u a, TwPack (I := I) (l := l) (Z := Z) H F (Q a) u a) : Formalism.L2.Herm.TwChTied (I.rec7 l Z) inQ where
  eCls0 u μ := I.eCls0 l u μ
  eStab0 u μ c := stab0Equiv (l := l) u μ c _
  eY _ _ _ _ := Equiv.refl _
  de_eq _ _ _ _ _ _ := rfl
  twisted_character_eq u μ φ c y := by
    show φ ((I.eCls0 l u μ).symm (I.eCls0 l u μ c)) y = φ c y
    exact congrArg (fun c' => φ c' y) (Equiv.symm_apply_apply _ c)
  Q := Q
  Q_iff := hQ
  Ch u μ i := ((p u μ).St i).Ch
  ChFin u μ i := ((p u μ).St i).fin
  Ch_m u μ := ((p u μ).St B.R.m).uniq rfl
  chOf u μ i := ((p u μ).St i).chOf
  lev u μ i h1 hm β := ((p u μ).St i).lev h1 hm β
  lat u μ i := I.latAt u μ i
  cls u μ _ i h1 hm β := ((p u μ).St i).cls h1 hm β
  levJ u μ _ := (p u μ).J.levJ
  Yb u μ _ := (p u μ).J.Yb
  YbFin u μ _ := (p u μ).J.YbFin
  YbAct u μ _ := (p u μ).J.YbAct
  yb u μ _ := (p u μ).J.yb
  yb_orbit u μ _ := (p u μ).J.yb_orbit
  levJ_Lb u μ h β := by
    have e1 := (((p u μ).St (B.R.m - 1)).car h (Nat.sub_le _ _) β).Lb_eq
    have e2 := (p u μ).J.lb β
    rw [e1] at e2
    exact reL_inj _ e2
  levJ_le u μ h β := by
    have e1 := (((p u μ).St (B.R.m - 1)).car h (Nat.sub_le _ _) β).U_eq
    have e2 := (p u μ).J.le β
    rw [e1] at e2
    exact (Subgroup.map_le_map_iff_of_injective (reGL (rankN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) _).injective).1 e2
  levJ_stab u μ h β κ := by
    have e1 := (((p u μ).St (B.R.m - 1)).car h (Nat.sub_le _ _) β).U_eq
    have e2 := (p u μ).J.stab β κ
    rw [e1] at e2
    exact (Subgroup.mem_map_iff_mem (f := (reGL (rankN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) _).toMonoidHom)
      (reGL (rankN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) _).injective).symm.trans e2
  DGam_one _ _ := rfl
set_option maxHeartbeats 4000000 in

def twJ {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)} {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
    {inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop}
    (Q : I.ι → Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (hQ : ∀ a v, v ∈ Q a ↔ inQ a v)
    (p : ∀ u a, TwPack (I := I) (l := l) (Z := Z) H F (Q a) u a)
    (hoff : ∀ (u : B.Word) a, ∀ v ∈ Q a, ((B.T u : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal ∧ ∀ j, (((I.rec7 l Z).host.g j : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal) :
    Formalism.L2.Herm.TwChJointS (twT Q hQ p) H where
  gOf u μ i := ((p u μ).St i).gOf
  Uloc_off := by
    intro u μ i h1 hm β v hv
    intros
    exact ((p u μ).St i).offU h1 hm β v hv
  Lb_off u μ i h1 hm β v hv := congrArg _ (((p u μ).St i).offL h1 hm β)
  Q_off u μ := hoff u μ
theorem idY_twYS {inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop} {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)}
    {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)} (hF : ∀ u, I.StdF l Z u (F u))
    (Q : I.ι → Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (hQ : ∀ a v, v ∈ Q a ↔ inQ a v)
    (p : ∀ u a, TwPack (I := I) (l := l) (Z := Z) H F (Q a) u a) (u : B.Word) (μ : I.ι) (i : ℕ)
    (hi : i ≤ B.R.m) : I.IdY l Z u μ i hi (twYS (twT Q hQ p) F u μ i hi) := by
  intro y
  have e : (I.rec7 l Z).R.m = B.R.m := rfl
  show (eYS (F u) i hi y).1 = y.1
  unfold eYS
  split_ifs with h
  · exact (hF u).eY i hi h y
  · exact (hF u).eYC i (by omega) (by omega) y
set_option maxHeartbeats 8000000 in

def twW (hok : I.Ok) (pins : TC.Pins B X) (l0 : I.Law0 l) {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)}
    {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)} (hF : ∀ u, I.StdF l Z u (F u))
    {inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop}
    (Q : I.ι → Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (hQ : ∀ a v, v ∈ Q a ↔ inQ a v)
    (p : ∀ u a, TwPack (I := I) (l := l) (Z := Z) H F (Q a) u a)
    (hoff : ∀ (u : B.Word) a, ∀ v ∈ Q a, ((B.T u : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal ∧ ∀ j, (((I.rec7 l Z).host.g j : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal)
    (A : ∀ u a, TwAtT (I.tw l l0 Z) u a) (hA : ∀ u a, (A u a).eVT = Equiv.refl _) :
    TwFormsTiedS (I.rec7 l Z) (I.tw l l0 Z) (twT Q hQ p) (twJ Q hQ p hoff) F := by
  refine'
    { atT := A
      ch u μ _ i h1 hm β := ((p u μ).St i).K h1 hm β
      car u μ _ i h1 hm β := ((p u μ).St i).car h1 hm β
      chi_fin u μ hμ i h1 hm β := ((p u μ).St i).chiFin hμ h1 hm β
      chi_offC u μ _ i h1 h2 β κ κ' e hv := ((p u μ).St i).chiC h1 h2 β κ κ' e hv
      chi_offM u μ _ h1 β κ κ' e hv := (p u μ).top.chiM h1 β κ κ' e hv
      chiJ u μ _ := (p u μ).J.chiJ
      chiJ_eq u μ _ _ β κ κ' e := (p u μ).J.chiJ_eq β κ κ' e
      val u μ _ i h1 hm := by
        have hv := GlobalTheory.T.hermitianChart_complex_rational_integral_forms I hok pins l Z u μ i hm _ _ _ (fun β => ((p u μ).St i).K h1 hm β) (twYS (twT Q hQ p) F u μ i hm)
          (((p u μ).St i).reads h1 hm) (idY_twYS hF Q hQ p u μ i hm)
        exact ⟨hv.Fi, hv.rat, fun w _ => hv.lat w trivial⟩
      dil u μ _ i h1 hm := GlobalTheory.T.diamondOperators_on_charts I hok pins l Z u μ i hm _ _ _ (fun β => ((p u μ).St i).K h1 hm β) (twYS (twT Q hQ p) F u μ i hm)
        ((A u μ).eV (F u).atT) (((p u μ).St i).reads h1 hm) (((p u μ).St i).fk h1 hm) (idY_twYS hF Q hQ p u μ i hm) (by
          intro v
          show ((F u).atT.eV ((A u μ).eVT v)).1 = _
          rw [hA u μ]
          exact (hF u).eV v)
      ipV u μ i hi := (GlobalTheory.Mem.Col2.MetricTie.ipV_norm_tie I hok pins l Z u μ i hi _ (idY_twYS hF Q hQ p u μ i hi)).1
      norm u μ i hi := (GlobalTheory.Mem.Col2.MetricTie.ipV_norm_tie I hok pins l Z u μ i hi _ (idY_twYS hF Q hQ p u μ i hi)).2
      twisted_e0_at_mu0_eq_eMu0 u x := GlobalTheory.T.stepZeroFormsIdentification_referenceTuple_eq_self I hok l Z l0 u x, .. }
  all_goals
    intro u μ h κ κ' e hv
    exact (p u μ).off κ κ' e hv
def twJS {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)} {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
    {inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop}
    (Q : I.ι → Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (hQ : ∀ a v, v ∈ Q a ↔ inQ a v)
    (p : ∀ u a, TwPack (I := I) (l := l) (Z := Z) H F (Q a) u a) : SymmetricTwistedJointForms (twT Q hQ p) F where
  J_g u μ _ j v hv x hx := (p u μ).J.J_g j v hv x hx
  J_off u μ _ v hv hb := (p u μ).J.J_off v hv hb
  yG u μ _ := (p u μ).J.yG
  yG_smul u μ _ κ y j v hv := (p u μ).J.yG_smul κ y j v hv
  YQ u μ _ := (p u μ).J.YQ
  yQ u μ _ := (p u μ).J.yQ
  y_inj u μ _ := (p u μ).J.y_inj
  yQ_off u μ _ := (p u μ).J.yQ_off
end
end GlobalTheory.Mem.Col2.TC
end

set_option allowUnsafeReducibility true in
attribute [local instance_reducible] GlobalTheory.Mem.Col2.TC.swap_ex GlobalTheory.Mem.Col2.TC.reL_inj GlobalTheory.Mem.Col2.TC.idY_twYS GlobalTheory.Mem.Col2.TC.TwStep.uniq GlobalTheory.Mem.Col2.TC.TwStep.readsQ GlobalTheory.Mem.Col2.TC.TwStep.offK GlobalTheory.Mem.Col2.TC.TwStep.car GlobalTheory.Mem.Col2.TC.TwStep.reads GlobalTheory.Mem.Col2.TC.TwStep.mk.injEq GlobalTheory.Mem.Col2.TC.TwStep.fin GlobalTheory.Mem.Col2.TC.TwStep.fk GlobalTheory.Mem.Col2.TC.TwStep.mk.inj GlobalTheory.Mem.Col2.TC.TwStep.chiFin GlobalTheory.Mem.Col2.TC.TwStep.offL GlobalTheory.Mem.Col2.TC.TwStep.mk.sizeOf_spec GlobalTheory.Mem.Col2.TC.TwStep.offU GlobalTheory.Mem.Col2.TC.TwStep.chiC GlobalTheory.Mem.Col2.TC.TwPack.top GlobalTheory.Mem.Col2.TC.TwPack.mk.sizeOf_spec GlobalTheory.Mem.Col2.TC.TwPack.off GlobalTheory.Mem.Col2.TC.TwPack.mk.inj GlobalTheory.Mem.Col2.TC.TwPack.mk.injEq GlobalTheory.Mem.Col2.TC.TopP.top GlobalTheory.Mem.Col2.TC.TopP.topk GlobalTheory.Mem.Col2.TC.TopP.chiM


