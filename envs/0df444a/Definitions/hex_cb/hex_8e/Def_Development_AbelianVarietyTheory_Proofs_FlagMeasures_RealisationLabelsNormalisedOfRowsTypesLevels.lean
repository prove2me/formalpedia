-- Prove2me | Definitions.hex_cb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationLabelsNormalisedOfRowsTypesLevels
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationLabelsNormalisedOfRowsTypesLevels
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T17:27:42.688458+00:00
-- url     : https://prove2.me/theorems/cb8e7f32-e02a-54e1-b096-c9533a087341
-- title:
--   Realisation Labels Normalised Of Rows Types Levels
-- statement:
--   Definitions and structural lemmas for Realisation Labels Normalised Of Rows Types Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealisationLabelsNormalisedOfRowsTypesLevels.lean

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_a9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LabelsFixedByTupleOperatorOfTypeSeriesStatement
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
open scoped TensorProduct
namespace GlobalTheory.LabPinAt
end GlobalTheory.LabPinAt


