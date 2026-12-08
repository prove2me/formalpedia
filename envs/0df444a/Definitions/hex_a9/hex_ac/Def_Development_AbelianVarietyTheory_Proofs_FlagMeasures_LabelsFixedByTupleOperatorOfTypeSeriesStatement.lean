-- Prove2me | Definitions.hex_a9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LabelsFixedByTupleOperatorOfTypeSeriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LabelsFixedByTupleOperatorOfTypeSeriesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:55:19.829026+00:00
-- url     : https://prove2.me/theorems/a9acdebb-31b5-5c76-a6b8-cd9daa3af9fe
-- title:
--   Labels Fixed By Tuple Operator Of Type Series Statement
-- statement:
--   Definitions and structural lemmas for Labels Fixed By Tuple Operator Of Type Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LabelsFixedByTupleOperatorOfTypeSeriesStatement.lean

import Mathlib
import Definitions.hex_6c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LabelsFixedByTupleOperatorOfTypeSeries
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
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


