-- Prove2me | Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T08:23:51.570698+00:00
-- url     : https://prove2.me/theorems/8cf34a0e-204e-5e55-99f7-b05379d25a05
-- title:
--   Covol XOf Covol
-- statement:
--   Definitions and structural lemmas for Covol XOf Covol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CovolXOfCovol.lean

import Mathlib
import Definitions.hex_89.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TupleReadBaseTupleEqFamily
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_03.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSmallIffOpo
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_f6.hex_3e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Gs
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop
namespace GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
abbrev unitE : ℝ := p.Z.l3u
abbrev mainT : ℝ := p.Z.l3m i
abbrev dat : Datum p.T.Q.H := p.T.Q.Dw ((i : ℕ) + 1)
abbrev Gk : WTZ D.host.E := wtZ (wtA (p.κ i)) (p.κ i).n
abbrev Gs (s : ℤ) : WTZ D.host.E := shiftG (dat p i) (wtA (p.κ i)) (p.κ i).n s
abbrev uW : Weight (dat p i) := uWt (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1)
abbrev uM : Weight (dat p i) := uMinus (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1) (cZero D ((i : ℕ) + 1))
abbrev kap : ℝ := sizeK (dat p i) (wtA (p.κ i)) (p.κ i).n
abbrev Cov : Type 1 := Deep p.T.toCore ((i : ℕ) + 1)
abbrev latDeep (Y : Cov p i) := Y.latOver (Gk p i) (typeK p.fw p.F.lv2 i)
def lenT (PP : ℝ) : ℕ := ⌈PP ^ 2 * (dimFlag (dat p i) : ℝ) ^ 2 * (D.R.k : ℝ) / (D.R.m : ℝ)⌉₊
def zed (PP : ℝ) (u1 : Weight (dat p i)) : ℝ :=
  7 * ((dimFlag (dat p i) : ℝ) ^ 2 / lenT p i PP + dimFlag (dat p i) * rhoB (dat p i) u1)
def binT (PP : ℝ) : ℝ := ((lenT p i PP - 1).choose (dimFlag (dat p i)) : ℕ)
abbrev Quo (PP : ℝ) (u1 : Weight (dat p i)) : Prop := IsQuot (dat p i) (D.R.k - 1) (lenT p i PP) (cZero D ((i : ℕ) + 1)) (uW p i) u1
def muCore : ℝ := slope_sq (nrmK p.fw i) (latTypeK p.fw p.F.lv2 i)
def GramAt : Prop :=
  HasGram (nrmR p.R.toRealDat i) ∧ (latAll p.R.toRealDat i).FG ∧ latGood p.R.toRealDat p.F.lv2 i ≠ ⊥ ∧
    GoodW (p.T.U ((i : ℕ) + 1)) (xiR D) (p.T.V ((i : ℕ) + 1)) (p.T.dict ((i : ℕ) + 1)) (Gk p i)
def RecAt : Prop :=
  Formalism.DivisionValues.lcv ((p.S false).XW i) ((p.S false).M i) / ((p.S false).D : ℝ) ≤
    -slope_sq (nrmR p.R.toRealDat i) (latGood p.R.toRealDat p.F.lv2 i)
def CutAt : Prop :=
  eGood p.R.toRealDat i ∘ₗ eGood p.R.toRealDat i = eGood p.R.toRealDat i ∧
  (∀ σ x y, nrmR p.R.toRealDat i σ (eGood p.R.toRealDat i x + (y - eGood p.R.toRealDat i y)) ^ 2 =
    nrmR p.R.toRealDat i σ (eGood p.R.toRealDat i x) ^ 2 + nrmR p.R.toRealDat i σ (y - eGood p.R.toRealDat i y) ^ 2) ∧
  (∀ x ∈ latType p.R.toRealDat p.F.lv2 i,
    ((Fintype.card p.P.Gp : ℕ) : D.what₂.LL) • eGood p.R.toRealDat i x ∈ latType p.R.toRealDat p.F.lv2 i) ∧
  2 * Real.log (Fintype.card p.P.Gp : ℕ) ≤ L.sc.b
def BadAt : Prop :=
  (Formalism.HN.rkK (latBad p.R.toRealDat p.F.lv2 i) : ℝ) ≤
    3 * Real.exp (-(L.sc.x ^ (L.sc.ez / 7))) * Formalism.HN.rkK (latType p.R.toRealDat p.F.lv2 i)
def LamAt (A : ℝ) : Prop := slopeMax_sq (nrmR p.R.toRealDat i) (latAll p.R.toRealDat i) ≤ L.sc.x ^ A * L.sc.b
def SizeAt (PP A : ℝ) : Prop :=
  1 ≤ L.sc.b ∧ L.sc.b ≤ unitE p ∧ unitE p ≤ L.sc.x ^ A * L.sc.b ∧ |mainT p i| ≤ L.sc.x ^ A * L.sc.b ∧
  |mainT p i| ≤ PP * kap p i ∧ L.sc.b ≤ PP * kap p i ∧
  ((i : ℕ) + 1 < D.R.m → (∃ u1, Quo p i PP u1) ∧ ∀ u1, Quo p i PP u1 →
    3 * dimFlag (dat p i) + 5 ≤ lenT p i PP ∧ 0 ≤ rhoB (dat p i) u1 ∧ rhoB (dat p i) u1 < 1 ∧ zed p i PP u1 < 1)
def MeasAt (C : ℝ) : Prop :=
  ∀ σ : D.what₂.LL →+* ℂ, ∃ c : ℝ, 0 < c ∧ |Real.log c| ≤ C * unitE p ∧
    ∀ f : p.T.cuspA ((i : ℕ) + 1) (wtA (p.κ i)) (p.κ i).n,
      nrmR p.R.toRealDat i σ ((p.fw.e i f : (p.R.toRealDat.FW i).WK) : Fin (p.R.toRealDat.nW i) → D.what₂.LL) =
        c * petW (p.T.U ((i : ℕ) + 1)) (xiR D) (p.T.V ((i : ℕ) + 1)) (p.T.dict ((i : ℕ) + 1)) (Gk p i)
          (σ.comp (algebraMap p.T.Q.c.F D.what₂.LL)) f
def RatAt : Prop :=
  latType p.R.toRealDat p.F.lv2 i = Submodule.span (𝓞 D.what₂.LL)
    {y | y ∈ (p.R.toRealDat.FW i).MK ∧ y ∈ spType p.R.toRealDat p.F.lv2 i}
def CoreAt (C : ℝ) : Prop :=
  muCore p i - C * unitE p ≤
    slope_sq (nrmR p.R.toRealDat i) (latType p.R.toRealDat p.F.lv2 i)
def LowAt (C : ℝ) : Prop := -mainT p i - C * unitE p ≤ muCore p i
def AnchorAt (C : ℝ) : Prop :=
  |mainT p i - ∑ τ : Psi p.T.Q.H, (((dat p i).p : ℝ) - (dat p i).q) * anchor (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1) τ *
      (ofRecord D L p.Del p.h0).logOm| ≤ C * unitE p ∧
  (∑ τ : Psi p.T.Q.H, |(anchor (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1) τ : ℝ)|) * (dat p i).q * L.sc.L ≤ C * unitE p ∧
  (D.R.f : ℝ) * D.R.r * D.R.nV * L.sc.L ≤ L.sc.b
variable (Y : Cov p i)
def GoodCov : Prop :=
  Y.GoodL L.sc.L (391 * zBase L ^ 2) ∧
  (∀ σ, GoodEmb Y.d.c₂ σ → ∀ g τ k, ‖dmin ((Y.U σ).X (Y.dict σ g).1).Gm (Y.dict σ g).2 τ k‖ = 1) ∧
  ∀ σ, GoodEmb Y.d.c₂ σ → ∃ hr : (D.sp.W ((i : ℕ) + 1)).rank = D.R.r, ∀ k, ModelW (D.sp.W ((i : ℕ) + 1)) hr ((Y.U σ).X k)
def DeepGoodAt : Prop :=
  Y.GoodAt (Gk p i) ∧ Y.GoodAt (Gs p i (-(cZero D ((i : ℕ) + 1)))) ∧ Y.GoodAt (Gs p i (cZero D ((i : ℕ) + 1))) ∧ Y.GoodAt (wtOf (dat p i) (uM p i) 0) ∧
    0 < Y.rk (Gs p i (-(cZero D ((i : ℕ) + 1)))) ∧ Finite (Comp Y.d.Xo₂ Y.d.c₂) ∧ Nonempty (Comp Y.d.Xo₂ Y.d.c₂) ∧
    ∀ Z, GoodOn Y.U (xiR D) (fun _ => D.sp.W ((i : ℕ) + 1)) Y.dict Z (wtOf (dat p i) (uM p i) 0)
def RingAt : Prop :=
  slope_sq (Y.nrm (Gk p i)) (latDeep p i Y) - 2 * L.sc.b ≤ muCore p i
def MapsAt : Prop :=
  ∃ (n : ℕ) (φ : Fin n → Y.V (Gs p i (-(cZero D ((i : ℕ) + 1)))) →ₗ[Y.d.c₂.F] Y.V (Gk p i)),
    (∀ h, ∀ f ∈ latW Y.U (Gs p i (-(cZero D ((i : ℕ) + 1)))), φ h f ∈ latDeep p i Y) ∧ (∀ f, (∀ h, φ h f = 0) → f = 0) ∧
    (∀ σ f, ∑ h, Y.nrm (Gk p i) σ (φ h f) ^ 2 ≤ Real.exp (2 * L.sc.b) * Y.nrm (Gs p i (-(cZero D ((i : ℕ) + 1)))) σ f ^ 2) ∧
    n * Formalism.HN.rkK (latDeep p i Y) ≤ Y.rk (Gs p i (cZero D ((i : ℕ) + 1)))
def RkAt (PP : ℝ) : Prop :=
  (Y.rk (Gs p i (cZero D ((i : ℕ) + 1))) : ℝ) ≤ (1 + L.sc.b / (PP * kap p i)) * Y.rk (Gs p i (-(cZero D ((i : ℕ) + 1))))
def GminAt (PP : ℝ) : Prop :=
  ∃ s : Set (Y.V (Gk p i)), s ⊆ (latDeep p i Y : Set (Y.V (Gk p i))) ∧
    (∀ y ∈ s, ∀ σ, Y.nrm (Gk p i) σ y ≤ Real.exp (PP * kap p i)) ∧
    (latDeep p i Y : Set (Y.V (Gk p i))) ⊆ (Submodule.span Y.d.c₂.F s : Set (Y.V (Gk p i)))
def FlatDegAt : Prop := GlobalTheory.FlatLine.FlatDegree Y.U (xiR D) (ofRecord D L p.Del p.h0).logOm
def FlatAt (C : ℝ) : Prop :=
  Y.mu (wtOf (dat p i) (uM p i) 0) - mainT p i - C * unitE p ≤ Y.mu (Gs p i (-(cZero D ((i : ℕ) + 1))))
def UAt (C : ℝ) : Prop := -(C * unitE p) ≤ Y.mu (wtOf (dat p i) (uM p i) 0)
def DegAt (u1 : Weight (dat p i)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ Z, δ ≤ Y.dg u1 Z ∧ Y.dg u1 Z ≤ δ / (1 - rhoB (dat p i) u1)
def ShareAt (PP : ℝ) (u1 : Weight (dat p i)) : Prop :=
  ∀ Z, binT p i PP * Y.dg u1 Z ≤ Y.rkC (uM p i) Z ∧ (1 - zed p i PP u1) * Y.rkC (uM p i) Z ≤ binT p i PP * Y.dg u1 Z
def HeightAt (PP C : ℝ) (u1 : Weight (dat p i)) : Prop :=
  ∃ (cs cc X : ℝ) (sl : Comp Y.d.Xo₂ Y.d.c₂ → ℝ), 0 ≤ cs ∧ 0 ≤ cc ∧ 0 ≤ X ∧
    (∀ Z, 0 ≤ Y.ht u1 Z + cs) ∧ (∀ Z, (1 - rhoB (dat p i) u1) * max 0 (sl Z + cs) ≤ Y.ht u1 Z + cs + cc) ∧
    -X ≤ (∑ᶠ Z, sl Z) / (Nat.card (Comp Y.d.Xo₂ Y.d.c₂) : ℝ) ∧
    lenT p i PP * X ≤ C * unitE p ∧ lenT p i PP * cc ≤ C * unitE p ∧
    cs * (6 * dimFlag (dat p i) + 10 + lenT p i PP * (zed p i PP u1 + 2 * rhoB (dat p i) u1)) ≤ C * unitE p
def HSAt (PP C : ℝ) (u1 : Weight (dat p i)) : Prop :=
  ∃ A R : ℝ, 0 < A ∧ 0 ≤ R ∧ A * Real.log (max A 1) + R ≤ C * unitE p ∧
    ∀ Z, binT p i PP * Y.dg u1 Z * (lenT p i PP * Y.ht u1 Z - 3 * (dimFlag (dat p i) + 1) * |Y.ht u1 Z| -
      A * Real.log (2 + |Y.ht u1 Z|) - R) ≤ Y.degC (uM p i) Z
def SumAt : Prop :=
  2 * ((∑ᶠ Z, Y.degC (uM p i) Z) / ∑ᶠ Z, Y.rkC (uM p i) Z) ≤ Y.mu (wtOf (dat p i) (uM p i) 0)
def RecTied (D : D7) (L : SizeData₂ D) : Prop := GlobalTheory.FinalJoin2.FieldSmall D L ∧ GlobalTheory.GLq.ESerTie D
def RowsT : Prop := p.Rows ∧ RecTied D L
def EvTied {eps : ℝ} (Fm : FamP eps) (Q : ∀ (x : ℝ) (hx : Fm.x1 < x) (ι : Fm.Ix x), Pt Fm x hx ι → Prop) : Prop :=
  ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ (ι : Fm.Ix x) (p : Pt Fm x hx ι), RowsT p → Q x hx ι p
def FamilyCompatibility {eps : ℝ} (Fm : FamP eps) : Prop := ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ ι : Fm.Ix x, RecTied (Fm.D x ι) (Fm.L x ι)
def Lifts (Q : ∀ {eps : ℝ} (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (ι : Fm.Ix x) (p : Pt Fm x hx ι) (i : Fin (Fm.D x ι).R.m)
    (PP C : ℝ), Prop) : Prop :=
  Closed FamHyp fun Fm _ => ∃ C : ℝ, 0 ≤ C ∧ EvTied Fm fun x hx ι p => ∀ i, Q Fm x hx ι p i (Fm.parT x hx ι).PP C
def Covers (Q : ∀ {eps : ℝ} (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (ι : Fm.Ix x) (p : Pt Fm x hx ι) (i : Fin (Fm.D x ι).R.m)
    (_Y : Cov p i) (PP C : ℝ), Prop) : Prop :=
  Lifts fun Fm x hx ι p i PP C => (i : ℕ) + 1 < (Fm.D x ι).R.m →
    ∀ Y : Cov p i, GoodCov p i Y → Q Fm x hx ι p i Y PP C
def Gram : Prop := Lifts fun _ _ _ _ p i _ _ => GramAt p i
def Rec : Prop := Lifts fun _ _ _ _ p i _ _ => RecAt p i
def Cut : Prop := Lifts fun _ _ _ _ p i _ _ => CutAt p i
def Bad : Prop := Lifts fun _ _ _ _ p i _ _ => BadAt p i
def abelian₂ : Prop := Lifts fun _ _ _ _ p i _ C => LamAt p i C
def Size : Prop := Lifts fun _ _ _ _ p i PP C => SizeAt p i PP C
def Meas : Prop := Lifts fun _ _ _ _ p i _ C => MeasAt p i C
def Rat : Prop := Lifts fun _ _ _ _ p i _ _ => RatAt p i
def CoreLe : Prop := Lifts fun _ _ _ _ p i _ C => CoreAt p i C
def Low : Prop := Lifts fun _ _ _ _ p i _ C => LowAt p i C
def Anchor : Prop := Lifts fun _ _ _ _ p i _ C => AnchorAt p i C
def LowDef : Prop := Lifts fun Fm x _ ι p i _ C => (i : ℕ) + 1 = (Fm.D x ι).R.m → LowAt p i C
def DeepEx : Prop := Lifts fun Fm x _ ι p i _ _ => (i : ℕ) + 1 < (Fm.D x ι).R.m →
  ∃ Y : Cov p i, GoodCov p i Y
def DeepGood : Prop := Covers fun _ _ _ _ p i Y _ _ => DeepGoodAt p i Y
def Ring : Prop := Covers fun _ _ _ _ p i Y _ _ => RingAt p i Y
def Maps : Prop := Covers fun _ _ _ _ p i Y _ _ => MapsAt p i Y
def Rk : Prop := Covers fun _ _ _ _ p i Y PP _ => RkAt p i Y PP
def Gmin : Prop := Covers fun _ _ _ _ p i Y PP _ => GminAt p i Y PP
def FlatDeg : Prop := Covers fun _ _ _ _ p i Y _ _ => FlatDegAt p i Y
def Flat : Prop := Covers fun _ _ _ _ p i Y _ C => FlatAt p i Y C
def ULow : Prop := Covers fun _ _ _ _ p i Y _ C => UAt p i Y C
def SumC : Prop := Covers fun _ _ _ _ p i Y _ _ => SumAt p i Y
def Deg : Prop := Covers fun _ _ _ _ p i Y PP _ => ∀ u1, Quo p i PP u1 → DegAt p i Y u1
def Share : Prop := Covers fun _ _ _ _ p i Y PP _ => ∀ u1, Quo p i PP u1 → ShareAt p i Y PP u1
def Height : Prop := Covers fun _ _ _ _ p i Y PP C => ∀ u1, Quo p i PP u1 → HeightAt p i Y PP C u1
def HS : Prop := Covers fun _ _ _ _ p i Y PP C => ∀ u1, Quo p i PP u1 → HSAt p i Y PP C u1
def CovolX : Prop := Closed FamHyp fun Fm CH =>
  ∃ C0 : ℝ, 0 ≤ C0 ∧ EvTied Fm fun _ _ _ p => ∀ C, C0 ≤ C → (p.S false).L3 (p.N C CH)
example (h : Low) : LowDef :=
  Closed.imp h fun _ _ _ ⟨C, h0, a, h⟩ => ⟨C, h0, a, fun x hx hle ι p hp i _ => h x hx hle ι p hp i⟩
example (h : Formalism.MainNotions.WeightAlgebra.PO D L < 0) : ¬ RecTied D L := fun h' =>
  absurd ((Real.log_natCast_nonneg _).trans h'.1.1) (not_le.2 h)
end GlobalTheory.CovTop
end


