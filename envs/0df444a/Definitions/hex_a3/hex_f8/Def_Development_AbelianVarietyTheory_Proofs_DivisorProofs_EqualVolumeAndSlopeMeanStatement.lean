-- Prove2me | Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMeanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMeanStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:44:03.939988+00:00
-- url     : https://prove2.me/theorems/a3f8e3f1-68c7-5c62-a2bb-30d28a1f6cc2
-- title:
--   Equal Volume And Slope Mean Statement
-- statement:
--   Definitions and structural lemmas for Equal Volume And Slope Mean Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualVolumeAndSlopeMeanStatement.lean

import Mathlib
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMean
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


