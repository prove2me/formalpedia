-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredRuntimeCertificate.body_time_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T00:20:21.24623+00:00
-- url     : https://prove2.me/submissions/6c797d72-e7a3-4958-b424-bd242f239161

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_f1.hex_c8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredTerminalReceipt
import Definitions.hex_76.hex_f2.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredFinalReady
import Definitions.hex_b5.hex_51.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredPrefixRuntimeIdentity
import Definitions.hex_04.hex_97.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredRuntimeBounds
import Definitions.hex_94.hex_9c.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredQueryBudget
import Definitions.hex_42.hex_b4.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryProfileRuntime
import Definitions.hex_49.hex_31.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredRuntimeCertificate
import Theorems.hex_dc.hex_23.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalColoredRuntimeCertificate_time_le
import Theorems.hex_ee.hex_7f.Thm_Light_Compiler_Holds_output
import Theorems.hex_1d.hex_15.Thm_ThreeSum_ColorBandBounds_time_le
import Theorems.hex_34.hex_c7.Thm_ThreeSum_EncodedColorSourcesCosts_time_le
import Theorems.hex_ba.hex_78.Thm_ThreeSum_EncodedColorStageCosts_time_le
import Theorems.hex_25.hex_5c.Thm_ThreeSum_EncodedColorWantedCosts_time_le
import Theorems.hex_e4.hex_28.Thm_ThreeSum_LightKaratsuba_time_le
import Theorems.hex_e3.hex_0a.Thm_ThreeSum_LightTernaryFixedChannelLoop_time_le
import Theorems.hex_59.hex_ee.Thm_ThreeSum_SourceFiniteCosts_time_le
import Theorems.hex_0a.hex_45.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseBudget_threshold
import Theorems.hex_cf.hex_38.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseFrames_output
import Theorems.hex_8c.hex_27.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaQueryTimeMonotone_selected
import Theorems.hex_35.hex_4e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_d1.hex_7d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedCollisions_selected
import Theorems.hex_c3.hex_fc.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalColoredPrefixRuntimeIdentity_init_time
import Theorems.hex_5d.hex_bd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalColoredRuntimeBounds_selected


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredRuntimeCertificate
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalConcreteProfile WeightedGlobalLocalParameters WeightedGlobalColoredLoopSetup
open WeightedGlobalColoredTerminalReceipt WeightedGlobalActualPrefixRuntime
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
variable {κ : ℕ}
variable (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (initial : ℕ→ℤ)
variable [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredRuntimeCertificate
theorem _root_.solution (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (hinputs : WeightedGlobalArenaFixedParameters.InputGuards P.K P.m P.radix κ n) :
    let S:=WeightedGlobalColoredLoopSetup.setup P n free menu c A B C initial
    LightWeightedGlobalColorPreparationProof.time n (J P n) (n^κ)+
      LightWeightedGlobalArenaTemplate.time P.allocation.E+LightTernaryInitialBudgets.time P.K+S.initTime+
      LightWeightedGlobalPreparedPostSelection.time
        (WeightedGlobalArenaSourceSetup.setup (r:=rounds P n) P.maps P.threshold P.cap P.output
          (WeightedGlobalColoredFinalReady.selected P n free menu c A B C initial)) P.H
        (WeightedGlobalColoredFinalReady.cleanup P n free A B C)
        (keysB P n free menu c A B C initial) (keysC P n free menu c A B C initial)+10000≤P.colorTime n := by
  intro S
  have hh:=time_le P n free menu c A B C initial hmeta hinputs
  have hi : S.initTime=WeightedGlobalActualSeedRuntime.allPrefixTime (k:=P.k) P.maps P.output
      (state P n free menu c A B C initial).phase (state P n free menu c A B C initial).arena
      (state P n free menu c A B C initial).seeds n :=
    WeightedGlobalColoredPrefixRuntimeIdentity.init_time P n free menu c A B C initial
      (WeightedGlobalColoredFinalReady.selected P n free menu c A B C initial)
      (WeightedGlobalColoredFinalReady.cleanup P n free A B C)
      (keysB P n free menu c A B C initial) (keysC P n free menu c A B C initial)
  unfold WeightedGlobalActualColoredRuntime.time at hh
  rw [←hi] at hh
  change LightWeightedGlobalColorPreparationProof.time n (J P n) (n^κ)+
      LightWeightedGlobalArenaTemplate.time P.allocation.E+LightTernaryInitialBudgets.time P.K+S.initTime+
      (LightWeightedGlobalPreparedPostSelection.time
        (WeightedGlobalArenaSourceSetup.setup (r:=rounds P n) P.maps P.threshold P.cap P.output
          (WeightedGlobalColoredFinalReady.selected P n free menu c A B C initial)) P.H
        (WeightedGlobalColoredFinalReady.cleanup P n free A B C)
        (keysB P n free menu c A B C initial) (keysC P n free menu c A B C initial)+673)+10000≤P.colorTime n at hh
  omega
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredRuntimeCertificate
