-- Prove2me | Definitions.hex_6d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureFundamentalDomainLtOfDeepPointBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureFundamentalDomainLtOfDeepPointBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:50:11.971738+00:00
-- url     : https://prove2.me/theorems/6dc7a6a8-6aa2-50f0-8ae8-9ba0630d1b95
-- title:
--   Measure Fundamental Domain Lt Of Deep Point Bound Statement
-- statement:
--   Definitions and structural lemmas for Measure Fundamental Domain Lt Of Deep Point Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureFundamentalDomainLtOfDeepPointBoundStatement.lean

import Mathlib
import Definitions.hex_3a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureFundamentalDomainLtOfDeepPointBound
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepKernelBound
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


