-- Prove2me | Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IterationAndLinearityCuspidal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IterationAndLinearityCuspidal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:33:23.859872+00:00
-- url     : https://prove2.me/theorems/49cc0f5b-5f55-5edc-aa73-5f0a3d5508af
-- title:
--   Iteration And Linearity Cuspidal
-- statement:
--   Definitions and structural lemmas for Iteration And Linearity Cuspidal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IterationAndLinearityCuspidal.lean

import Mathlib
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainDownEqLiftAlongPath
import Definitions.hex_52.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneLessEqTopBesselLevelPeriod
import Definitions.hex_41.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalVectorsRowAndColumnPaths
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridVertexMeasureEqOfSameNormalisation
import Definitions.hex_c2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunctionFockVectorRightwardArrow
import Definitions.hex_f6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrorExponentStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_99.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColconSplitFamAppend
import Definitions.hex_4c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftTOppTens
import Definitions.hex_cb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevJGridSuccIndep
import Definitions.hex_1a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIteratedInvariantIntegralLinearAndCongr
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_80.hex_ca.Thm_Formalism_MainNotions_LatticeVariant_chain
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_83.Thm_GlobalTheory_CanonGaugeAssembly_Cob_chain
import Theorems.hex_ff.hex_c5.Thm_GlobalTheory_CentreComm_CommOnSm_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_FockHol_CoeffDiff_fock
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_8c.hex_4a.Thm_GlobalTheory_HolDict_Chart_chain
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_29.hex_f0.Thm_GlobalTheory_RowChain_nFlag_diag
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_fb.hex_16.Thm_GlobalTheory_SS_Dil_chain
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.DIV GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowChain
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
variable {D : D7}
section Lin
variable {ψ : AddChar (AF D.host.F) ℂ} {T₀ : HSp D}
end Lin
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
def topVNRow {M₀ : Vol G} (h₀ : M₀.IsRow) : GlobalTheory.Unf.VolN (besDecAt G 0 ((D.R.m - 2) / 2) top_idx) :=
  volNOf (d := GlobalTheory.RowUnf.rowBes G 0 (by have := D.R.two_le_m; omega) ((D.R.m - 2) / 2) (by have := top_idx (D := D); omega))
    (nFlag_diag _ (lam _) (lam_ne _)).symm
    (GlobalTheory.RowUnf.topVolN G M₀ h₀ (by have := D.R.two_le_m; omega) (by have := top_idx (D := D); omega))
end GlobalTheory.RowChain
namespace GlobalTheory.RowChain
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) (M : Vol G) (t : T)
def rowLift (P : PolRow G) (d : SchRow G) (F : Fn G (.grid 0 D.R.m)) : Fn G (.grid D.R.m D.R.m) :=
  liftP W M (rowPath T D.R.m D.R.m) (rowFam D.R.m D.R.m fun i => W.fock (.chi i D.R.m) (d i) (P i)) F
def downPure (P : PolDown G) (d : SchDown G t) : PureT G (downPath t D.R.m D.R.m) :=
  downFam t D.R.m D.R.m fun j => W.fock (.mu t D.R.m j) (d j) (P j)
variable {M t} in

def oppPer (hM : M.Is t) (P : PolRow G × PolDown G) (d : SchRow G × SchDown G t) (φ : Fn G (.top 0)) (F : Fn G (.grid 0 D.R.m)) :
    (chain G W t hM).Var → ℂ :=
  colPer W hM _ 0 top_idx (topVN hM) (chainData G W t hM (downPure W t P.2 d.2)) (rowLift W M P.1 d.1 F) φ 1
variable {W M t}
end GlobalTheory.RowChain
namespace GlobalTheory.RowChain
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.FlipRun
end GlobalTheory.RowChain
namespace GlobalTheory.RowChain
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.FlipRun GlobalTheory.RowUnf GlobalTheory.RowVal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
end GlobalTheory.RowChain
end


