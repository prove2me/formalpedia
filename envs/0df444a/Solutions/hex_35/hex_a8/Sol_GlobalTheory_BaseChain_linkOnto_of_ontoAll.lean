-- Prove2me | solution 1 for GlobalTheory.BaseChain.linkOnto_of_ontoAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:06:04.573987+00:00
-- url     : https://prove2.me/submissions/2f97876b-1965-425a-a89c-f0f87d210e18

import Mathlib
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StageY
import Definitions.hex_3a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainCommutationValidStatement
import Definitions.hex_9b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStageYValidStatement
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStageXValidStatement
import Definitions.hex_32.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowsMemBaseChainStageZeroStatement
import Definitions.hex_50.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepWeilDatumStatement
import Definitions.hex_9d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepThetaFunctionsStatement
import Definitions.hex_ad.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepThetaLiftStatement
import Definitions.hex_1f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainTopWeilDatumStatement
import Definitions.hex_de.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainTopThetaFunctionsStatement
import Definitions.hex_19.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainTopThetaLiftStatement
import Definitions.hex_44.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyLinkOnto
import Theorems.hex_48.hex_12.Thm_GlobalTheory_BaseChain_stepX_is
import Theorems.hex_25.hex_e8.Thm_GlobalTheory_BaseChain_reach_dn
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_5a.hex_42.Thm_GlobalTheory_ChainEquiv_step
import Theorems.hex_75.hex_03.Thm_GlobalTheory_ChainLiftEquiv_step
import Theorems.hex_93.hex_7b.Thm_GlobalTheory_ChainLiftEquiv_stepX
import Theorems.hex_89.hex_a4.Thm_GlobalTheory_Core_Rk_RowsInh_gap
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_2d.hex_7d.Thm_GlobalTheory_T_base_chain_commutation_valid
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_T_base_chain_stage_X_valid
import Theorems.hex_f7.hex_97.Thm_GlobalTheory_T_base_chain_stage_Y_valid
import Theorems.hex_ff.hex_c8.Thm_GlobalTheory_T_rows_mem_base_chain_stage_zero
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_7c.hex_d3.Thm_PI_UnitaryGroupMassFormula_LCG_DIdx_step
import Theorems.hex_f5.hex_c9.Thm_PI_UnitaryGroupMassFormula_QmMove_step
import Theorems.hex_ef.hex_b3.Thm_PI_WAU_B_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BaseChain
open GlobalTheory.ChainOnto
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}
namespace GlobalTheory.BaseChain
theorem _root_.solution : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX} (W : RealPack ex) (u : D.what₂.Word),
    PkHyp W → GlobalTheory.ChainOnto.OntoAll D → ∀ f : FamCh W u, f.RowOK → LinkOnto f := by
  intro D L hT Gi Gl Kc Yd cX ex W u hP hO f hf n h T hT
  have e : 2 * n + 1 + 1 = D.R.m := by omega
  have hX : (stageX W).Is (com W) (2 * n + 1 + 1) := e ▸ GlobalTheory.T.base_chain_stage_X_valid W hP
  have hR := Reach.step (reach_dn f hP hf (2 * n + 1) (by omega)) hX (stepX f (2 * n) h) (stepX_is f hP hf (2 * n) h)
  obtain ⟨G, hG⟩ := hO hP.gap (com W) (GlobalTheory.T.base_chain_commutation_valid W hP) (stageY W 0) (GlobalTheory.T.base_chain_stage_Y_valid W hP 0 (by omega)) (2 * n + 1 + 1) (by omega)
    _ _ hR ⟨T, GlobalTheory.T.rows_mem_base_chain_stage_zero W hP T hT⟩
  exact ⟨G, congrArg Subtype.val hG⟩
end GlobalTheory.BaseChain
