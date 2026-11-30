-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredLoopCall.lifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:11:03.364361+00:00
-- url     : https://prove2.me/submissions/58e8327d-7823-4397-8171-f874e8fe8ca9

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_be.hex_29.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredPrefixCall
import Definitions.hex_7f.hex_d5.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredSeedABI
import Definitions.hex_36.hex_81.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredLoopABI
import Definitions.hex_b1.hex_b4.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredLoopReady
import Definitions.hex_a3.hex_12.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredLoopAllocationScalars
import Definitions.hex_b4.hex_74.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredLoopCall
import Theorems.hex_82.hex_d1.Thm_ThreeSum_SharedReportingBankData_Tables_reporting
import Theorems.hex_64.hex_ae.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaLoop_Ready_init_meets
import Theorems.hex_cf.hex_38.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseFrames_output
import Theorems.hex_35.hex_4e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_a8.hex_25.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalColoredPrefixCall_lift
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum
  WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredLoopCall
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalConcreteProfile WeightedGlobalLocalParameters WeightedGlobalColoredLoopSetup
open LightWeightedGlobalColoredInitializationProof
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {κ : ℕ}
variable (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (initial : ℕ → ℤ)
variable [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredLoopCall
theorem _root_.solution {lim : Limits} {d : ℕ} (μ : ℕ → ℤ)
    (HR : WeightedGlobalArenaLoop.Ready (setup P n free menu c A B C initial) lim (d + 2))
    (hk : Kept initial μ (input P n free A B C).free)
    (ht :
      Seg μ (addr (input P n free A B C).free (cells P n) 0)
        (WeightedGlobalArenaHeaderAgreement.templateValues (input P n free A B C) P.p P.m P.F))
    (hs : Seg μ (addr (input P n free A B C).free (cells P n) 2) ((setup P n free menu c A B C initial).seedHeader 0)) :
    let S := setup P n free menu c A B C initial
    Meets lim P.color 249 (d + 1) S.initArgs μ S.initTime
      (fun z ν => z = ((P.p ^ (rounds P n) : ℕ) : ℤ) ∧ WeightedGlobalArenaLoop.Invariant S S.rounds ν) :=
  by
  let S := setup P n free menu c A B C initial
  have hm := HR.init_meets μ hk ht hs
  have hh :=
    WeightedGlobalColoredPrefixCall.lift (radix := P.radix) (D := P.allocation.D) (E := P.allocation.E) (K := P.K)
      (bDigit := P.radix) (a := P.p ^ (2 * P.K)) (b := P.drift) (scaleBase := P.scale) (p := P.p) (R :=
      4 ^ fixedLength P.m) (F := P.F) (m := P.m) (alpha2 := fixedAlpha P.m 2) (alphaRank := alphaRank P.m) (localQ :=
      TernaryCodeSemantics.address P.output.val) (L := fixedLength P.m) S.raws S.words S.mapCodes
      ((WeightedGlobalNativeCompleteFrontend.localRecords P.maps P.cap false).map
        (TernaryCanonicalDictionaries.native false P.maps))
      ((WeightedGlobalNativeCompleteFrontend.localRecords P.maps P.cap false).map TernaryCanonicalDictionaries.wordCode)
      ((WeightedGlobalNativeCompleteFrontend.localRecords P.maps P.cap false).map TernaryCanonicalDictionaries.mapCode)
      ((WeightedGlobalNativeCompleteFrontend.localRecords P.maps P.cap true).map
        (TernaryCanonicalDictionaries.native true P.maps))
      ((WeightedGlobalNativeCompleteFrontend.localRecords P.maps P.cap true).map TernaryCanonicalDictionaries.wordCode)
      ((WeightedGlobalNativeCompleteFrontend.localRecords P.maps P.cap true).map TernaryCanonicalDictionaries.mapCode)
      (WeightedGlobalExecutable.reporting P.maps P.cap P.K) (WeightedGlobalExecutable.reportingMain (p := P.p) P.K) hm
  exact hh
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredLoopCall
