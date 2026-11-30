-- Prove2me | solution 1 for ThreeSum.WeightedGlobalColoredSeedABI.budgeted_template
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T03:28:45.435206+00:00
-- url     : https://prove2.me/submissions/809061c4-580e-4a51-a223-93a7111db396

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_52.hex_83.Def_Submission_Weighted_Global_LightTernaryColoredInitializationProof
import Definitions.hex_d6.hex_d6.Def_Submission_Weighted_Global_TernaryArenaInitialSeedHeader
import Definitions.hex_b7.hex_21.Def_Submission_Weighted_Global_TernaryPreparedOriginals
import Definitions.hex_67.hex_e1.Def_Submission_Weighted_Global_TernaryColoredSeedABI
import Theorems.hex_71.hex_7e.Thm_ThreeSum_WeightedGlobalColoredSeedABI_budgeted_header
import Theorems.hex_9e.hex_9d.Thm_ThreeSum_WeightedGlobalColoredSeedABI_template

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalColoredSeedABI
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory LightWeightedGlobalPrefixFinish
open LightWeightedGlobalColoredInitializationProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace ThreeSum.WeightedGlobalColoredSeedABI
theorem _root_.solution (I : Input) (A : Inputs) (p n U R F q K bDigit : ℕ)
    (hleft : A.leftTagged=A.Bmatrix) (hright : A.rightTagged=A.Cmatrix) :
    budgetedValues (LightWeightedGlobalArenaTemplate.seedValues
      (frame (values n U I.free A.Bmatrix I.nB A.Cmatrix I.nC A.Omatrix I.requesterCount A.positions A.menu A.J p R F q))
      I.free I.capacity) K bDigit n A.J I.requesterCount=
      header (config p 0 I A 0) (q*q) 1 1 1 (n^2) (n^2)
        (LightTernaryInitialBudgets.initial K bDigit n A.J I.requesterCount) (addr I.free I.capacity 8) :=by
  rw [template I A p n U R F q hleft hright]
  exact budgeted_header _ _ _ _ _ _ _
end ThreeSum.WeightedGlobalColoredSeedABI
