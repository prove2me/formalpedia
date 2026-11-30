-- Prove2me | Definitions.hex_67.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPower
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:24:39.376204+00:00
-- url     : https://prove2.me/theorems/67d9d1b1-a7da-44da-814e-8d2b325ed5a9
-- title:
--   Shift Functional Linear Root Power
-- statement:
--   Definitions and structural lemmas for Shift Functional Linear Root Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalLinearRootPower.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly.DerivPow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
end GlobalTheory.FlagPoly.DerivPow


