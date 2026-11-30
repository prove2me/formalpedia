-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaSelectedSigned.left_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T22:51:16.518382+00:00
-- url     : https://prove2.me/submissions/891562f0-3c8c-4526-a908-0c15acc8690c

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d6.hex_ab.Def_Submission_Weighted_Global_TernaryArenaSelectedTerminal
import Definitions.hex_a8.hex_20.Def_Submission_Weighted_Global_TernarySignedFeatureHash
import Definitions.hex_30.hex_c1.Def_Submission_Weighted_Global_TernaryArenaNativeComplete
import Definitions.hex_04.hex_0a.Def_Submission_Weighted_Global_TernaryArenaSelectedSigned
import Theorems.hex_e5.hex_7d.Thm_ThreeSum_TernarySignedLayout_feature_abs
import Theorems.hex_4c.hex_00.Thm_ThreeSum_TernarySignedModes_leftRaw_abs


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSelectedSigned
open TernarySignedReduction TernarySignedLayout WeightedGlobalNativeRequesterCoverage
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSelectedBudgets
open WeightedGlobalArenaSelectedTerminal WeightedGlobalArenaBudgetExistence WeightedGlobalCoverGoodMaps
set_option maxHeartbeats 5000000
variable {p m F : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalArenaSelectedSigned
theorem _root_.solution {U radix J : ℕ} (hb : 1<radix) (B : ℕ→ℤ) (j i : ℕ) :
    (left U radix J B j i).natAbs≤radix := by
  have hh := feature_abs (TernarySignedModes.leftRaw_abs (U := U) (J := J) hb (B j)) i
  rw [←Int.natCast_natAbs] at hh
  exact_mod_cast hh
end ThreeSum.WeightedGlobalArenaSelectedSigned
