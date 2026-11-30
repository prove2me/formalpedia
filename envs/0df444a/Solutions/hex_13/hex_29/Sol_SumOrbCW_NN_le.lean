-- Prove2me | solution 1 for SumOrbCW.NN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:47:10.866154+00:00
-- url     : https://prove2.me/submissions/4415c81d-34b0-445d-88cf-9d82c5022e3a

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a1.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_TauPlBijective
import Definitions.hex_9a.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_SizeGe
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open SumOrbCW
variable {D : D7}
namespace SumOrbCW
theorem _root_.solution (i : ℕ) (hi : i < D.R.m) : (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) ≤ Nm D ^ 2 := by
  have h1 : D.R.N i ≤ D.R.N D.R.m := by
    unfold Formalism.BasicNotions.Ranks.N
    exact Nat.add_le_add_left (Nat.mul_le_mul hi.le le_rfl) _
  have h2 : D.R.N (i + 1) ≤ D.R.N D.R.m := by
    unfold Formalism.BasicNotions.Ranks.N
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_of_lt hi) le_rfl) _
  unfold Formalism.MainNotions.G.Nm
  rw [sq]
  exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2) (by positivity) (by positivity)
end SumOrbCW
