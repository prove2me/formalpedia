-- Prove2me | Definitions.hex_28.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioUnitStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:51:38.135077+00:00
-- url     : https://prove2.me/theorems/284373b7-7b6f-5605-8100-ba0700339e52
-- title:
--   Lower Bound Log Ratio Unit Statement
-- statement:
--   Definitions and structural lemmas for Lower Bound Log Ratio Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLogRatioUnitStatement.lean

import Mathlib
import Definitions.hex_d4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioUnit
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


