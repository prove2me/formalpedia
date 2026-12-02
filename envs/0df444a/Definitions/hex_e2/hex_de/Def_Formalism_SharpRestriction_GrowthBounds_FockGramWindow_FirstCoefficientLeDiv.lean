-- Prove2me | Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T13:05:23.74161+00:00
-- url     : https://prove2.me/theorems/e2defdc9-eeb0-5418-a520-a6bd64b23aa3
-- title:
--   First Coefficient Le Div
-- statement:
--   Definitions and structural lemmas for First Coefficient Le Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/FirstCoefficientLeDiv.lean

import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
section Deg
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
end Deg
end Formalism.MainNotions.G.GramWindowAlt
end


