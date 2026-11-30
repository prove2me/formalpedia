-- Prove2me | Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalfStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalfStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:43:17.227091+00:00
-- url     : https://prove2.me/theorems/324ec632-6e11-5fa9-bfc8-2d4b4bbad42d
-- title:
--   Lower Bound Log Ratio Half Statement
-- statement:
--   Definitions and structural lemmas for Lower Bound Log Ratio Half Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLogRatioHalfStatement.lean

import Mathlib
import Definitions.hex_93.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalf
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder


