-- Prove2me | solution 1 for PI.SzEatI.W.card_univ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:46.201562+00:00
-- url     : https://prove2.me/submissions/f11e7739-7ddc-48bc-a95c-baddbea99e64

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
section counts
variable {D : D7}
private theorem card_HH_lemma : Fintype.card (HH D) = D.R.n := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_fin _
end counts
section sizes
variable {D : D7} (L : SizeData₂ D)
end sizes
section real
end real
end PI.SzEatI.W
end
end

set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7}
namespace PI.SzEatI.W
theorem _root_.solution : (Fintype.card (Bool × HH D) : ℝ) = (D.R.f : ℝ) := by
  rw [Fintype.card_prod, Fintype.card_bool, card_HH_lemma]
  norm_num [Formalism.BasicNotions.Ranks.f]
end PI.SzEatI.W
