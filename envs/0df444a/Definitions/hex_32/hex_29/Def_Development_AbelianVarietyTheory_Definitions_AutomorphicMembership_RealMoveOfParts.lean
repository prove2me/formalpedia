-- Prove2me | Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T09:20:53.849779+00:00
-- url     : https://prove2.me/theorems/322948e6-a29b-57db-b993-26b8968b00ea
-- title:
--   Real Move Of Parts
-- statement:
--   Definitions and structural lemmas for Real Move Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RealMoveOfParts.lean

import Mathlib
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Forms
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OfFirstStepLoc
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_cd.hex_08.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_model
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_1f.hex_d7.Thm_Formalism_IndefR_LatticeTransfer_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_b1.hex_94.Thm_Formalism_L2_DIV_ChainTie_evidence
import Theorems.hex_fe.hex_f9.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGC_core
import Theorems.hex_82.hex_41.Thm_Formalism_L2_SG_Pf_VanishNConj_core
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_3e.hex_8f.Thm_GlobalTheory_Mem_R3_Rw_ExtN_ext
import Theorems.hex_c8.hex_28.Thm_GlobalTheory_Mem_R3_Rw_Ext_extN
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_ab.hex_ea.Thm_GlobalTheory_SS_Smoothening_Cov_union
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_SymLin_core
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_d4.hex_1a.Thm_GlobalTheory_TwistField_OneMapOverL_pins
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_ef.hex_88.Thm_PI_ScalarPairDr_W_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_98.hex_e8.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_core
import Theorems.hex_55.hex_75.Thm_PsiCondAllPf_core
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
section Abstract
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.L2 (NExpTied)
open Formalism.L2.Host (embLL0 CharFrame)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeightCounting.SerMove
variable {D D' : D7}
structure BigHost (D : D7) : Prop where
  host : HostHyp D
  std : ∀ j, FWT.VStd D j
  size : 8 * D.R.f * D.R.r + 4 ≤ D.R.nV
structure Frames (X : RealSide D) (X' : RealSide D') : Prop where
  Pg : HEq X.R.Pg X'.R.Pg
  ψ : HEq X.R.ψ X'.R.ψ
  θ : HEq X.R.θ X'.R.θ
  ΛV : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.ΛV j) (X'.R.ΛV j')
  ΛW : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.ΛW j) (X'.R.ΛW j')
  βV : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.βV j) (X'.R.βV j')
  βW : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.βW j) (X'.R.βW j')
  BV : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.BV j) (X'.R.BV j')
  vacP : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.vacP j) (X'.R.vacP j')
  MW : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → SameModel (model X j) (model X' j')
  v₀ : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' →
    SameVec (X.geo.v₀ j (sg0 D X.A3.A)) (X'.geo.v₀ j' (sg0 D' X'.A3.A))
structure Chars (X : RealSide D) (X' : RealSide D') : Prop where
  eta : HEq X.R.eta X'.R.eta
  mu0 : ∀ (j : Fin D.R.m), HEq (X.R.mu0 ((j : ℕ) + 1)) (X'.R.mu0 ((j : ℕ) + 1))
  Cmu0 : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.C.mu0 j) (X'.R.C.mu0 j')
  delAt : ∀ l, HEq (X.R.C.delAt l) (X'.R.C.delAt l)
structure Grps (X : RealSide D) (X' : RealSide D') (ι : D.what₂.LL →+* D'.what₂.LL) (γ : X.Γ ≃* X'.Γ) : Prop where
  eG : ∀ g, HEq (X.R.eG g) (X'.R.eG (γ g))
  cG : HEq X.cG X'.cG
  P0 : ∀ g, g ∈ X.F.P0 ↔ γ g ∈ X'.F.P0
  ψ0 : ∀ (g : X.F.P0) (g' : X'.F.P0), γ g = g' → (X'.F.ψ0 g' : D'.what₂.LL) = ι (X.F.ψ0 g : D.what₂.LL)
def PlCl (X : RealSide D) (X' : RealSide D') : Prop :=
  ∀ i' t' P', P' ∈ X'.R.Q t' → P' ∈ D'.ntw.pD i' → ∃ t, ∃ P ∈ X.R.Q t, HEq P P'
def IoCl (X : RealSide D) (X' : RealSide D') (ι : D.what₂.LL →+* D'.what₂.LL) : Prop :=
  ∃ c0L c0L', IsCoef X c0L ∧ IsCoef X' c0L' ∧ ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' →
    ∀ (u : ∀ τ, lowT (model X j) τ) (u' : ∀ τ, lowT (model X' j') τ), SameVec (M := model X j) (M' := model X' j') (fun τ => u τ) (fun τ => u' τ) →
    ∀ (F : VV D.what₂.LL (FWT.lamV D j)) (F' : VV D'.what₂.LL (FWT.lamV D' j')),
      HEq (MvPolynomial.map ι (F : Formalism.L2.DIV.Pol D.what₂.LL D.what₂.Tau (Vc D j).rank))
        (F' : Formalism.L2.DIV.Pol D'.what₂.LL D'.what₂.Tau (Vc D' j').rank) →
      HEq (X.R.ioP j (PiTensorProduct.tprod ℂ u) (c0L j F)) (X'.R.ioP j' (PiTensorProduct.tprod ℂ u') (c0L' j' F'))
def FormsCl (X : RealSide D) (X' : RealSide D') (ι : D.what₂.LL →+* D'.what₂.LL) (eK : X.core.Q.c.F ≃+* X'.core.Q.c.F)
    (γ : X.Γ ≃* X'.Γ) : Prop :=
  ∃ forms : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → KsIso ι eK γ (X.R.FW j) (X'.R.FW j'),
  ∀ (j : Fin D.R.m) (j' : Fin D'.R.m) (h : (j : ℕ) = j') (x : (X.R.FW j).WK),
    SameMap (evidence X j x) (evidence X' j' ((forms j j' h).φ x))
end GlobalTheory.HeightCounting.SerMove
end Abstract
section States
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace GlobalTheory.HeightCounting.SerMove
variable {K : Ctx} {B B' : Base} {f : Top.Fr B.toPre} {f' : Top.Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T}
  {w' : ColW B' f' T'} {P : Pre2 K w} {P' : Pre2 K w'}
abbrev Geo (x : St P) := GlobalTheory.RealGeo.GeoHalf x.m.z.core x.m.z.R.toRealDat fun _ => 1
abbrev datAt (x : St P) (g : Geo x) : Dat (w.st x.o.Z) w.I P.hX T P.Wt := { x.m.z with geo := g }
theorem finite_tup (P : Pre2 K w) : Finite (TupU w.I (usedOf w.I T P.Wt)) := by
  have hs : ({τ | τ = (Formalism.L2.DIV.mu0F (X := B.fields) (tuOf w.I (usedOf w.I T P.Wt))).1 ∨ τ ∈ tuOf w.I (usedOf w.I T P.Wt)} :
      Set _).Finite :=
    (Set.finite_singleton _).union (tuOf w.I (usedOf w.I T P.Wt)).finite_toSet
  exact hs.to_subtype
def sideAt (x : St P) (g : Geo x) (hg : GlobalTheory.RealGeo.InGeo g) (a : BigHost (Dof x)) : GlobalTheory.TwInputs.RealSide (Dof x) :=
  GlobalTheory.TwInputs.RealSide.ofPins g x.m.z.pins x.m.intersectionNumber_baseChange hg (finite_tup P) a.host a.std a.size
structure Link (x : St P) (x' : St P') (ι : (Dof x).what₂.LL →+* (Dof x').what₂.LL) (e : ↥(Dof x').LL0 ≃+* ↥(Dof x).LL0)
    (g : Geo x) (g' : Geo x') : Prop where
  ov : K.Over B'.toPre
  kpx : KPx B' f'
  forced : Forced K B' T'
  start' : Start K B' f' T' w'
  enl : Enl B B'
  fr : HEq f' f
  start : Start K B f T w
  px : HEq w'.px w.px
  sel : HEq w'.I.sel w.I.sel
  J : HEq w'.I.J w.I.J
  δ : HEq w'.δ w.δ
  ext : Ext P.z P'.z
  cp : GlobalTheory.TwInputs.Move.CopyTw (Dof x) (Dof x') ι e
  gal : SameGal (Dof x) (Dof x')
  extN : ExtN (datAt x g) (datAt x' g')
end GlobalTheory.HeightCounting.SerMove
end States
end


