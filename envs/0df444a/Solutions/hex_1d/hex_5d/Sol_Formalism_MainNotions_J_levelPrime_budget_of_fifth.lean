-- Prove2me | solution 1 for Formalism.MainNotions.J.levelPrime_budget_of_fifth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:06:33.762137+00:00
-- url     : https://prove2.me/submissions/394bbb31-e5aa-4662-a3bc-91e7a9ae8f65

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {C : ℝ} (h : ∀ u, product_first_zeroth_parts.WeightBudgetBound D u L C) : WeightDegreeSizes.LevelPrimeBudget D L C := by
  unfold WeightDegreeSizes.LevelPrimeBudget
  exact h
end Formalism.MainNotions.J
