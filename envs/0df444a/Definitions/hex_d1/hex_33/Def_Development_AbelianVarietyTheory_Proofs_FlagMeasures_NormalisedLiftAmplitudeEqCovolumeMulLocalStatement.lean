-- Prove2me | Definitions.hex_d1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedLiftAmplitudeEqCovolumeMulLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedLiftAmplitudeEqCovolumeMulLocalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:59:11.815908+00:00
-- url     : https://prove2.me/theorems/d133d75c-7333-5747-996b-d8882fd9c785
-- title:
--   Normalised Lift Amplitude Eq Covolume Mul Local Statement
-- statement:
--   Definitions and structural lemmas for Normalised Lift Amplitude Eq Covolume Mul Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalisedLiftAmplitudeEqCovolumeMulLocalStatement.lean

import Mathlib
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedLiftAmplitudeEqCovolumeMulLocal
import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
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


