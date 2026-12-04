-- Prove2me | Definitions.hex_cf.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelevantLiftNormalisedDataExistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelevantLiftNormalisedDataExistStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:30:50.347011+00:00
-- url     : https://prove2.me/theorems/cf52360b-d6b5-50d7-ab85-b9ddc071c14f
-- title:
--   Relevant Lift Normalised Data Exist Statement
-- statement:
--   Definitions and structural lemmas for Relevant Lift Normalised Data Exist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RelevantLiftNormalisedDataExistStatement.lean

import Mathlib
import Definitions.hex_a6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelevantLiftNormalisedDataExist
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar


