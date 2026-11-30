-- Prove2me | Definitions.hex_0c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HodgeWeightDominanceConditionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HodgeWeightDominanceConditionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:31:09.589063+00:00
-- url     : https://prove2.me/theorems/0c102fd1-e905-5f21-ba41-5d7895952110
-- title:
--   Hodge Weight Dominance Condition Statement
-- statement:
--   Definitions and structural lemmas for Hodge Weight Dominance Condition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HodgeWeightDominanceConditionStatement.lean

import Mathlib
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HodgeWeightDominanceCondition
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical


