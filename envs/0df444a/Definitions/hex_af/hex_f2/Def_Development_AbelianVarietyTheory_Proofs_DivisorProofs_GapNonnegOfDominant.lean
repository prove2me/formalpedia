-- Prove2me | Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:27.069708+00:00
-- url     : https://prove2.me/theorems/aff2e6e2-4156-5774-a44a-0d53ae67f4e5
-- title:
--   Gap Nonneg Of Dominant
-- statement:
--   Definitions and structural lemmas for Gap Nonneg Of Dominant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GapNonnegOfDominant.lean

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescription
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
namespace GlobalTheory.Mean4
end GlobalTheory.Mean4


