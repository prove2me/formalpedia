-- Prove2me | solution 1 for CrystallineSemistableComparison.witt_tf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:26.885139+00:00
-- url     : https://prove2.me/submissions/6faa3a9b-dc36-4fa9-8d7d-999aec67fac3

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_22.hex_f0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ExistsDpPow
import Theorems.hex_f5.hex_43.Thm_CrystallineSemistableComparison_witt_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable (l : ℕ) [hl : Fact l.Prime] (k : Type) [Field k] [CharP k l]
namespace CrystallineSemistableComparison
theorem _root_.solution : R.TF (WittVector l k) := fun n hn => by
  obtain ⟨v, u, hlu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hl.out.ne_one
  push_cast
  exact mul_mem (pow_mem (mem_nonZeroDivisors_of_ne_zero (WittVector.p_nonzero l k)) _) (witt_unit l k u hlu).mem_nonZeroDivisors
end CrystallineSemistableComparison
