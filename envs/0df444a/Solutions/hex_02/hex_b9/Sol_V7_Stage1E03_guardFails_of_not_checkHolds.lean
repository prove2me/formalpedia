-- Prove2me | solution 1 for V7.Stage1E03.guardFails_of_not_checkHolds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:27:39.136997+00:00
-- url     : https://prove2.me/submissions/4bd2d59b-13e6-4e24-83d9-16624844bd44

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
import Theorems.hex_36.hex_e2.Thm_V7_Stage1E03_check_eq_exact_of_observations
import Theorems.hex_e1.hex_e4.Thm_V7_Stage1E03_checkHolds_exact_iff


set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (p M : ℝ) (oracle : PairOracle d)
    (check : ObservableGuardCheck d)
    (hx : check.xPair = oracle.observe check.xPair.point)
    (hy : check.yPair = oracle.observe check.yPair.point)
    (hcheck : ¬ CheckHolds p M check) :
    GuardFails p M oracle check.failure := by
  have heq := check_eq_exact_of_observations oracle check hx hy
  rw [heq] at hcheck ⊢
  by_contra hnot
  exact hcheck ((checkHolds_exact_iff p M oracle _ _ _).mpr hnot)
end V7.Stage1E03
