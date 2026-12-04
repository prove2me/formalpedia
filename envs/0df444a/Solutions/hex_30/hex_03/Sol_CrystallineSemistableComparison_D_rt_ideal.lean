-- Prove2me | solution 1 for CrystallineSemistableComparison.D.rt_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:05:04.140949+00:00
-- url     : https://prove2.me/submissions/c843f7f5-0387-41e4-a3f8-53a4ba9fdc7b

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_41.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PowersGood
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesTens
import Theorems.hex_9a.hex_70.Thm_CrystallineSemistableComparison_D_rt_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (N : ℕ) : Ideal.span (Set.range (rt l)) ≤
    Ideal.span ((fun a => a ^ N) '' (Ideal.span (Set.range (rt l)) : Set (Ob l))) := by
  rw [Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  have hN : N ≤ l ^ N := (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
  rw [← rt_pow l k N, ← Nat.sub_add_cancel hN, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨rt l (k + N), Ideal.subset_span ⟨k + N, rfl⟩, rfl⟩)
end CrystallineSemistableComparison.D
