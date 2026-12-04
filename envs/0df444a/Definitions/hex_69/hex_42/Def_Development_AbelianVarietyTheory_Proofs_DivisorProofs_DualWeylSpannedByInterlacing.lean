-- Prove2me | Definitions.hex_69.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:56:33.444608+00:00
-- url     : https://prove2.me/theorems/6942c97c-ba18-56ee-af69-788cd8db0ca2
-- title:
--   Dual Weyl Spanned By Interlacing
-- statement:
--   Definitions and structural lemmas for Dual Weyl Spanned By Interlacing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylSpannedByInterlacing.lean

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
namespace GlobalTheory.BrCompare.Surj
open GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators
variable {K : Type} [Field K]
end GlobalTheory.BrCompare.Surj


