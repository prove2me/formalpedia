-- Prove2me | Definitions.hex_bd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryGroupCountEqMainTermStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryGroupCountEqMainTermStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T17:21:26.006319+00:00
-- url     : https://prove2.me/theorems/bde8d53f-24de-4a60-998c-a8382b69ed3a
-- title:
--   Definite Unitary Group Count Eq Main Term Statement
-- statement:
--   Definitions and structural lemmas for Definite Unitary Group Count Eq Main Term Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnitaryGroupCountEqMainTermStatement.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryGroupCountEqMainTerm
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_1e.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DefiniteFiniteCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff


