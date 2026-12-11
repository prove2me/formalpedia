-- Prove2me | Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T21:09:43.367718+00:00
-- url     : https://prove2.me/theorems/8e2face3-74c5-512f-99f6-bf7d3ffd2b82
-- title:
--   Lev True
-- statement:
--   Definitions and structural lemmas for Lev True, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LevTrue.lean

import Mathlib
import Definitions.hex_c8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsStdFr
import Definitions.hex_6b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FamCol
import Definitions.hex_28.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_XiEqXiOffMul
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_e1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartZero
import Definitions.hex_07.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioParts
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_71.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_laws
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_2d.hex_24.Thm_Formalism_GM_GammaExpansion_IsPD_mono
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_ba.hex_18.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mono
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_73.hex_85.Thm_Formalism_HC_HasWindows_mono
import Theorems.hex_ea.hex_54.Thm_Formalism_HC_Level_FormBAt_mono
import Theorems.hex_f2.hex_59.Thm_Formalism_IndefR_CxPass_Sand_IsPr_mono
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_7a.hex_d4.Thm_Formalism_L2_NChoiceTied_mono
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_20.hex_1f.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_4c.hex_f9.Thm_Formalism_MainNotions_FamU_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_8b.hex_d9.Thm_Formalism_MainNotions_JumpSetsAlt_S2_mono
import Theorems.hex_f1.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_mono
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_1c.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_KGe_mono
import Theorems.hex_31.hex_be.Thm_Formalism_MainNotions_OrbitPlaces_VGe_mono
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_65.hex_c9.Thm_Formalism_MainNotions_PDVN_IntAfter_mono
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_a7.hex_b6.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_mono
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_37.hex_9a.Thm_Formalism_MainNotions_WeightDegreeSizes_OrthoNormProductBound_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_StepBound_sq_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_f3.hex_46.Thm_GlobalTheory_Mem_Col2_LevOk_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_76.hex_74.Thm_GlobalTheory_QNormal_IntV_zero
import Theorems.hex_19.hex_08.Thm_GlobalTheory_SeeSaw_ClsPinF_laws
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_e2.hex_5c.Thm_PI_TermsAtPtFiniteW_IntE_zero
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fam
section Gen
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX} {W : RealPack ex} {u : D.what₂.Word} (a : GeoAll W u)
structure Cst where
  ε : ℕ → a.ι → 𝓀[a.k]ˣ
  op : ∀ j, BiOp (D.sp.X j) (D.sp.X (j + 1)) (D.sp.X (j + 1 + 1))
  r : ℕ → a.ι → ℝ
  e : ℕ → a.ι → ℤ
  cG : ℕ → ℂ
  sc : W.P.T → ℕ → ℂ
variable {a} (k : Cst a)
abbrev Cst.v : VCom (commOf (pk W) u a.g) := (a.v.withT (a.o.S k.ε) k.op).withCG k.cG
variable {row : ∀ t, RowCh (pk W) (lvP W) u a.g t} {col : ∀ t : W.P.T, ColCh u (D.chTw u (W.P.I.tup t))}
structure ColOut (w₀ w : ∀ t, VTup ((a.fam row col).t t))
    (F : ∀ t, GlobalTheory.QPl.QFam a.v ((a.fam row col).t t)) : Prop where
  ok : (a.fam row col).ColOK
  pins : ∀ t, (F t).Pins (w₀ t)
  same : ∀ t, (w t).Q = (w₀ t).Q ∧ (w t).eQ = (w₀ t).eQ ∧ (w t).eQT = (w₀ t).eQT ∧ (w t).cQ = (w₀ t).cQ ∧ (w t).FY = (w₀ t).FY ∧
    (w t).FT = (w₀ t).FT
  laws : ∀ t, QLaw a.v (w t) ∧ QLast a.v (w t) ∧ QFin a.v (w t)
  lev : ∀ t, QLev (a.fam row col) (F t)
  vec : ∀ t, QVec (a.fam row col) (w₀ t)
  FY : ∀ t j f, f ∈ (w₀ t).FY j ↔ ∀ i, ((F t).Q i).Typed j f
  FT : ∀ t f, f ∈ (w₀ t).FT
  FX : ∀ t j, j + 2 ≤ D.R.m → ∀ ψ ∈ (col t).Ram j, ∀ α y, (col t).rd j α ψ y ∈ (w t).FX j α
  atQ : ∀ t j, GlobalTheory.FinPl.CombAt (· ∈ (w₀ t).Q) ((w₀ t).eQ j) ∧ (∀ h, GlobalTheory.FinPl.CombAt (· ∈ (w₀ t).Q) ((w₀ t).eQT j h)) ∧
    ∀ α γ, GlobalTheory.FinPl.CombAt (· ∈ (w₀ t).Q) ((w t).dQ j α γ)
  e : ∀ t j α, (col t).e j α = ((w t).ε j α).mapDomain (· * a.g.b j) ∧
    ∀ g ∈ ((w t).ε j α).support, g ∈ GlobalTheory.FinPl.grpAt (Yc D j) (· ∈ (w₀ t).Q)
  eT : ∀ t n h β, (col t).eT n h β = ((w t).εT n h β).mapDomain (· * a.g.bT) ∧
    ∀ g ∈ ((w t).εT n h β).support, g ∈ GlobalTheory.FinPl.grpAt D.sp.X' (· ∈ (w₀ t).Q)
  dd : ∀ t j, j < D.R.m → ∀ α γ f, IsThetaFunO (pk W).ψ _ _ f → comb (pk W).ψ _ _ ((col t).dd j α γ) f =
    comb (pk W).ψ _ _ ((w t).dQ j α γ) (comb (pk W).ψ _ _ (a.v.dG j) (comb (pk W).ψ _ _ (a.v.dT j) f))
  read : ∀ t, ∃ S₀, ReadS a.o ((a.fam row col).t t) k.ε S₀
  sc : ∀ t, (w t).sc = k.sc t
  cT : ∀ t j ρ h, (w t).cT j = a.o.mono (k.r j) (k.e j) ((row t).sBF j ρ h).χW
  cv : ∀ t, CVEq k.v (w t)
  cK : ∀ t j, j < D.R.m → UnitRatio (qPrime W t) ((col t).cK j) ((col W.P.A3.A.μ0).cK j)
  cP : ∀ t, UnitRatio (qPrime W t) (col t).cP (col W.P.A3.A.μ0).cP
  zero : ChartZero (a.fam row col)
end Gen
section True
open GlobalTheory.Mem GlobalTheory.Mem.Col2
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)}
  {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX}
def LevTrue (W : RealPack ex) : Prop :=
  GlobalTheory.Core.Mi.IsTypePlaces (pk W).Pg ∧ (∀ PP, PP ∈ (pk W).Pg ↔ PP ∈ (B.primes X).vGs) ∧ ∀ t, (pk W).xiH t = I.xi (W.P.I.tup t)
structure AllTrue (W : RealPack ex) : Prop where
  pk : PkHyp W
  tr : TrueW W
  tq : TrueQ W
  tw : GlobalTheory.AdForm.TwStd W
  lev : LevTrue W
  rc : Nonempty (RealRec W.Q)
end True
end GlobalTheory.Fam
end


