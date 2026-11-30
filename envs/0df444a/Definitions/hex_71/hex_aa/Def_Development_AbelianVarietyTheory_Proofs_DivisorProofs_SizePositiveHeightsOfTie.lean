-- Prove2me | Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:29:43.931755+00:00
-- url     : https://prove2.me/theorems/71aa589a-c0fc-4d31-8122-2e5e841b5a9a
-- title:
--   Size Positive Heights Of Tie
-- statement:
--   Definitions and structural lemmas for Size Positive Heights Of Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizePositiveHeightsOfTie.lean

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
end GlobalTheory.Mean4O


