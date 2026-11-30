-- Prove2me | Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:43:00.318987+00:00
-- url     : https://prove2.me/theorems/4cdea1b7-4ed9-5003-8d70-54ef1f2b76c2
-- title:
--   Arithmetic Degree Prime Removal
-- statement:
--   Definitions and structural lemmas for Arithmetic Degree Prime Removal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreePrimeRemoval.lean

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalDecompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
namespace GlobalTheory.LatChange
end GlobalTheory.LatChange


