-- Prove2me | Definitions.hex_76.hex_f2.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredFinalReady
-- name    : WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredFinalReady
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T21:20:47.816458+00:00
-- url     : https://prove2.me/theorems/76f23812-ea3b-4f06-84a0-941469dc94a7
-- title:
--   TernaryColoredFinalReady
-- statement:
--   Definitions and structural lemmas for TernaryColoredFinalReady, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryColoredFinalReady.lean

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_f1.hex_c8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredTerminalReceipt
import Definitions.hex_dc.hex_7a.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaFinalGuardAllocation
import Definitions.hex_4a.hex_aa.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaCleanupAllocation
import Definitions.hex_49.hex_fd.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaQueryTimeMonotone
import Definitions.hex_b4.hex_58.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredPostABI
import Theorems.hex_26.hex_a4.Thm_ThreeSum_LightTernaryBankAssembly_layout
import Theorems.hex_31.hex_91.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankAssembly_layout
import Theorems.hex_d4.hex_c4.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaFinalBounds_cells
import Theorems.hex_a2.hex_8a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaFinalGuardAllocation_guards
import Theorems.hex_0a.hex_45.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseBudget_threshold
import Theorems.hex_cf.hex_38.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseFrames_output
import Theorems.hex_61.hex_c8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPrefixCommit_layout
import Theorems.hex_8c.hex_27.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaQueryTimeMonotone_selected
import Theorems.hex_35.hex_4e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_0a.hex_2d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSeedPrimitiveGuards_guards
import Theorems.hex_d1.hex_7d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedCollisions_selected
import Theorems.hex_6a.hex_21.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalPreparedOriginals_metadata
set_option autoImplicit false
namespace WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
namespace ThreeSum.WeightedGlobalColoredFinalReady
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPostSelection
open WeightedGlobalConcreteProfile WeightedGlobalLocalParameters WeightedGlobalColoredLoopSetup
open WeightedGlobalColoredTerminalReceipt
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
variable {κ : ℕ}
variable (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (initial : ℕ → ℤ)
variable [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
def selected : Input :=
  selectedInput (input P n free A B C) (n ^ κ) P.radix A.length (hash P n free menu c A B C initial)
    (fun i => A.getD i 0) (fun i => B.getD i 0) (fun i => C.getD i 0) (keysB P n free menu c A B C initial)
    (keysC P n free menu c A B C initial)
def cleanup :=
  WeightedGlobalArenaCleanupLayout.layout (input P n free A B C).free (cells P n) (LightTernaryColorPrelude.av free n)
    A.length (LightTernaryColorPrelude.bv free n) B.length (LightTernaryColorPrelude.cv free n) C.length
    (P.p ^ (rounds P n)) (2 * N P.m (rounds P n))
structure Ready (lim : Limits) (d : ℕ) (ν : ℕ → ℤ) : Prop where
  guards :
    WeightedGlobalArenaPostCertificate.Guards (r := rounds P n) P.maps P.threshold P.cap P.output
      (selected P n free menu c A B C initial) lim (d + 2) P.M n (n ^ κ) P.H B.length C.length
  cleanup :
    LightWeightedGlobalPreparedPostSelection.Inputs (cleanup P n free A B C) lim (d + 3) (n ^ κ)
      (2 * N P.m (rounds P n)) ν (fun i => A.getD i 0) (fun i => B.getD i 0) (fun i => C.getD i 0)
      (keysB P n free menu c A B C initial) (keysC P n free menu c A B C initial)
  metadata :
    WeightedGlobalArenaPostMemory.Metadata (r := rounds P n) P.maps P.threshold (selected P n free menu c A B C initial)
      ν
  host :
    ∀ i < 106,
      i ≠ 11 →
        i ≠ 34 →
          ν (addr (input P n free A B C).free (cells P n) 1 + i) =
            (LightWeightedGlobalCompactReporter.zeroCounts
                  (WeightedGlobalArenaSourceSetup.setup (r := rounds P n) P.maps P.threshold P.cap P.output
                    (selected P n free menu c A B C initial))).argv.getD
              i 0
end ThreeSum.WeightedGlobalColoredFinalReady
end
end WeightedCache3SUMRefinement_e1ae71d


