-- Prove2me | Definitions.hex_57.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatValueCoefficientBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatValueCoefficientBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:47:36.406052+00:00
-- url     : https://prove2.me/theorems/57a2e9c7-2bf5-4336-ba44-0b850808a9d6
-- title:
--   Flat Value Coefficient Bound
-- statement:
--   Definitions and structural lemmas for Flat Value Coefficient Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatValueCoefficientBound.lean

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSum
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
namespace GlobalTheory.Mean4.Central
end GlobalTheory.Mean4.Central


