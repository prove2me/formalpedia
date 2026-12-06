-- Prove2me | solution 1 for GlobalTheory.T.cusp_forms_rapid_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:18:25.262862+00:00
-- url     : https://prove2.me/submissions/77735b43-758a-4bc0-bab3-85d9e5598023

import Mathlib
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsRapidDecay
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_6f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsRapidDecayStatement
import Theorems.hex_ce.hex_f1.Thm_GlobalTheory_RapidDecay_cuspRapidDecay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta MeasureTheory NumberField Matrix GlobalTheory.CuspGeo
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay := by
  first | exact @GlobalTheory.RapidDecay.cuspRapidDecay | exact GlobalTheory.RapidDecay.cuspRapidDecay | (intros; apply GlobalTheory.RapidDecay.cuspRapidDecay <;> assumption)
end _root_.GlobalTheory.T
