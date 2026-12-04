-- Prove2me | Definitions.hex_47.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselLowestVectorLocalMassEqTransportedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselLowestVectorLocalMassEqTransportedStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:52:56.157467+00:00
-- url     : https://prove2.me/theorems/478dc07b-a3c7-5363-af6f-6f234e9162a9
-- title:
--   Bessel Lowest Vector Local Mass Eq Transported Statement
-- statement:
--   Definitions and structural lemmas for Bessel Lowest Vector Local Mass Eq Transported Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselLowestVectorLocalMassEqTransportedStatement.lean

import Mathlib
import Definitions.hex_1a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselLowestVectorLocalMassEqTransported
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar


