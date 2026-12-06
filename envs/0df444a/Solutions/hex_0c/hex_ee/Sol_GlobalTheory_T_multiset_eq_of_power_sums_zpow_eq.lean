-- Prove2me | solution 1 for GlobalTheory.T.multiset_eq_of_power_sums_zpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:01:32.612219+00:00
-- url     : https://prove2.me/submissions/f73c267c-2a85-4218-a61a-29f739cbbc4f

import Mathlib
import Definitions.hex_d1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetEqOfPowerSumsZpowEq
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_38.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetEqOfPowerSumsZpowEqStatement
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum
import Theorems.hex_25.hex_9b.Thm_GlobalTheory_multiset_eq_of_powerSums_zpow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] (z : k), z ≠ 0 → (∀ i : ℕ, 1 ≤ i → z ^ i ≠ 1) → ∀ J J' : Multiset ℤ, (∀ n : ℕ, (J.map fun h => (z ^ h) ^ n).sum = (J'.map fun h => (z ^ h) ^ n).sum) → J = J' := by
  first | exact @GlobalTheory.multiset_eq_of_powerSums_zpow_eq | exact GlobalTheory.multiset_eq_of_powerSums_zpow_eq | (intros; apply GlobalTheory.multiset_eq_of_powerSums_zpow_eq <;> assumption)
end _root_.GlobalTheory.T
