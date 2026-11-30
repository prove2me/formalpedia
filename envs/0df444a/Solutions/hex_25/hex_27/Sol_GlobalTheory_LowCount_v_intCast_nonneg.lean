-- Prove2me | solution 1 for GlobalTheory.LowCount.v_intCast_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:31:08.544964+00:00
-- url     : https://prove2.me/submissions/aa92596f-3ce7-4bfb-8bc6-8eca72f5ccf4

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_fb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreBoundsFactorialMultiIndexCapelli
import Definitions.hex_a2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DigitsSumLeLogbStatement
import Definitions.hex_3b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddValuationNatCastEqPadicValNatStatement
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowCountAllBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.LowCount
namespace GlobalTheory.LowCount
theorem _root_.solution {C : Type} [Field C] (v : AddValuation C (WithTop ℝ)) (z : ℤ) :
    0 ≤ v (z : C) := by
  have hn : ∀ n : ℕ, 0 ≤ v (n : C) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact le_trans (le_min ih (by simp)) (v.map_add _ _)
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · exact_mod_cast hn n
  · push_cast; rw [v.map_neg]; exact hn n
end GlobalTheory.LowCount
