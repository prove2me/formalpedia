-- Prove2me | Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAsymptoticExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAsymptoticExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:38:09.061099+00:00
-- url     : https://prove2.me/theorems/3d3e98aa-7426-5d13-926a-dfd22b053aa1
-- title:
--   Exact Asymptotic Exists
-- statement:
--   Definitions and structural lemmas for Exact Asymptotic Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExactAsymptoticExists.lean

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneousStatement
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionalsStatement
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaIndependentOfEmbeddingStatement
import Definitions.hex_1e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderSumConvergesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
namespace GlobalTheory.Mean4
end GlobalTheory.Mean4


