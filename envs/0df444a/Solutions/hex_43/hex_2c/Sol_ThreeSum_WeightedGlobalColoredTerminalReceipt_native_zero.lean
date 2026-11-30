-- Prove2me | solution 1 for ThreeSum.WeightedGlobalColoredTerminalReceipt.native_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T03:38:41.85053+00:00
-- url     : https://prove2.me/submissions/ef0d043f-66d1-463c-9a91-fb38997d1a46

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_8b.hex_46.Def_Submission_Weighted_Global_TernaryArenaTerminalReceipt
import Definitions.hex_c4.hex_e9.Def_Submission_Weighted_Global_TernaryColoredLoopSetup
import Definitions.hex_77.hex_55.Def_Submission_Weighted_Global_TernaryArenaSourceControlBudget
import Definitions.hex_a5.hex_58.Def_Submission_Weighted_Global_TernaryArenaSelectedCollisions
import Definitions.hex_8a.hex_ec.Def_Submission_Weighted_Global_TernaryColoredTerminalReceipt
import Theorems.hex_74.hex_ec.Thm_ThreeSum_WeightedGlobalArenaFixedParameters_pairFactor_pos
import Theorems.hex_9a.hex_bd.Thm_ThreeSum_WeightedGlobalArenaPhaseBudget_threshold
import Theorems.hex_8e.hex_31.Thm_ThreeSum_WeightedGlobalArenaPhaseFrames_output
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_a0.hex_c8.Thm_ThreeSum_WeightedGlobalArenaSelectedSigned_native_signed_zero
import Theorems.hex_b1.hex_37.Thm_ThreeSum_WeightedGlobalColoredLoopSetup_budgets
import Theorems.hex_cc.hex_a9.Thm_ThreeSum_WeightedGlobalConcreteProfile_Profile_F_gt_one


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalColoredTerminalReceipt
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalConcreteProfile WeightedGlobalLocalParameters WeightedGlobalArenaSelectedSigned
open WeightedGlobalColoredLoopSetup LightWeightedGlobalSeedScoreFactory
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
variable {κ : ℕ}
variable (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (initial : ℕ→ℤ)
variable [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
namespace ThreeSum.WeightedGlobalColoredTerminalReceipt
theorem _root_.solution (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (hinputs : WeightedGlobalArenaFixedParameters.InputGuards P.K P.m P.radix κ n) :
    WeightedGlobalNativeTensorScore.pairedPotential
      (WeightedGlobalArenaSourceSetup.setup (r:=rounds P n) P.maps P.threshold P.cap P.output
        (nativeInput P n free menu c A B C initial)) P.K (J P n)
      (WeightedGlobalArenaSelectedSigned.left (n^κ) P.radix (J P n) (fun i=>B.getD i 0))
      (WeightedGlobalArenaSelectedSigned.right (n^κ) P.radix (J P n) (fun i=>C.getD i 0))=0 := by
  let S:=setup P n free menu c A B C initial
  have hb := budgets P n free menu c A B C initial hmeta hinputs (rounds P n) le_rfl
  have hfac : 0<9*WeightedGlobalArenaBudgetExistence.pairFactor P.m P.F P.K :=
    WeightedGlobalArenaFixedParameters.pairFactor_pos (by have := P.F_gt_one;omega)
  exact WeightedGlobalArenaSelectedSigned.native_signed_zero P.maps P.threshold P.cap P.output
    (input P n free A B C) (arrays P n free menu A B C) P.K n (initialBudget P n A)
    (rounds P n) (n^κ) P.radix A.length P.M
    ((WeightedGlobalArenaFixedParameters.determinantBound P.K P.radix)^8)
    (S.state (rounds P n)) (fun i=>A.getD i 0) (fun i=>B.getD i 0) (fun i=>C.getD i 0)
    hb hfac P.driftBound hinputs.2.2.2.1 (hinputs.2.2.2.2.2.2 A.length hmeta.lengthA) hinputs.2.2.2.2.2.1
end ThreeSum.WeightedGlobalColoredTerminalReceipt
