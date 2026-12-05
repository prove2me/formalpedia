-- Prove2me | solution 1 for GlobalTheory.TypeAsm.nfExC_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:28:09.886163+00:00
-- url     : https://prove2.me/submissions/0cd15d03-18e5-47be-97ec-3d12a8f7f9cf

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_96.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInvLower
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_96.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProof
import Theorems.hex_a1.hex_dd.Thm_GlobalTheory_T_unitaryHostFieldArithmeticConditions
import Theorems.hex_af.hex_de.Thm_GlobalTheory_TypeAsm_NFEx_nfExC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
theorem solution : GlobalTheory.TypeAsm.NFExC := by
  exact GlobalTheory.TypeAsm.NFEx.nfExC GlobalTheory.T.unitaryHostFieldArithmeticConditions
