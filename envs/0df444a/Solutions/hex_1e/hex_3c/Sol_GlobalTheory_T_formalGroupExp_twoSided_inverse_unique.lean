-- Prove2me | solution 1 for GlobalTheory.T.formalGroupExp_twoSided_inverse_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:29:01.405053+00:00
-- url     : https://prove2.me/submissions/78f566ca-7aa8-437e-9261-4899d1bee6c7

import Mathlib
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Theorems.hex_a3.hex_f8.Thm_GlobalTheory_FGDepth_expOf_twoSided_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (d : ℕ) (G : LogFGL v d), IsExp G (expOf G) ∧ (∀ a, subst G.lg (expOf G a) = X a) ∧ ∀ ex, IsExp G ex → ex = expOf G := by
  first | exact @GlobalTheory.FGDepth.expOf_twoSided_unique | exact GlobalTheory.FGDepth.expOf_twoSided_unique | (intros; apply GlobalTheory.FGDepth.expOf_twoSided_unique <;> assumption)
end _root_.GlobalTheory.T
