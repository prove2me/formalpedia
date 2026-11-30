-- Prove2me | Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FarTermsModerateRegionOfFlagBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FarTermsModerateRegionOfFlagBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:58:11.354792+00:00
-- url     : https://prove2.me/theorems/de93eaaf-d2ca-5678-b730-e318a6149935
-- title:
--   Far Terms Moderate Region Of Flag Bound Statement
-- statement:
--   Definitions and structural lemmas for Far Terms Moderate Region Of Flag Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FarTermsModerateRegionOfFlagBoundStatement.lean

import Mathlib
import Definitions.hex_1c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FarTermsModerateRegionOfFlagBound
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermSum
import Definitions.hex_ce.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermsLatticeBound
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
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


