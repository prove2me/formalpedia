-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.R2.smul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:20:06.137481+00:00
-- url     : https://prove2.me/submissions/ba500857-d761-4cf4-8100-eae1ebaee977

import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_99.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenFiniteStatement
import Definitions.hex_94.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorHeckeStatement
import Definitions.hex_2a.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenStatement
import Definitions.hex_f9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenRealStatement
import Definitions.hex_04.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixedStatement
import Definitions.hex_2e.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubEigenTailHeckeStatement
import Definitions.hex_e8.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCountTailStatement
import Definitions.hex_46.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusExponentTailStatement
import Definitions.hex_fb.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponentStatement
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LeOfAddNegOne
import Definitions.hex_ac.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentToSaturationStatement
import Definitions.hex_ad.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_RExpRead
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_e9.hex_1b.Thm_GlobalTheory_OneFunctional_Contracts_congr
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_ea.Thm_PositivityTheory_Rg_BcB_Desc_Comp_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcB.F.Tail.R2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Tail.R2
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] {δ dh c p d : ℂ} {J y : M} (hne : δ ≠ 0)
    (hd : d = δ * dh) (h : (c * (d * p)) • y = δ • J) : J = (c * p * dh) • y := by
  have e : (c * (d * p)) • y = δ • ((c * p * dh) • y) := by
    rw [smul_smul, hd]
    congr 1
    ring
  rw [e] at h
  exact (smul_right_injective M hne h).symm
end PositivityTheory.Rg.BcB.F.Tail.R2
