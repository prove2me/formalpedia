-- Prove2me | Definitions.hex_01.hex_7c.Def_WSubmissionWeightedGlobalTernaryColoredRuntimeBounds
-- name    : WSubmissionWeightedGlobalTernaryColoredRuntimeBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:43:43.09957+00:00
-- url     : https://prove2.me/theorems/017c7fd8-a6e9-5783-bc78-0d56c41ae65e
-- title:
--   W module Submission.Weighted.Global.TernaryColoredRuntimeBounds
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_46.hex_ee.Def_WSubmissionWeightedGlobalTernaryColoredLoopAllocation
import Definitions.hex_10.hex_a8.Def_WSubmissionWeightedGlobalTernaryActualColoredRuntime
import Definitions.hex_0f.hex_04.Def_WSubmissionWeightedGlobalTernaryUniformQueryTime
import Definitions.hex_70.hex_87.Def_WSubmissionWeightedGlobalTernaryArenaSelectedCollisions
import Definitions.hex_ef.hex_cd.Def_WSubmissionWeightedGlobalTernaryArenaQueryTimeMonotone
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredRuntimeBounds
open WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup WeightedGlobalArenaSourceSetup
open WeightedGlobalArenaSeedCandidate LightWeightedGlobalSeedScoreFactory WeightedGlobalLocalParameters
open WeightedGlobalActualColoredRuntime
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {κ : ℕ}

def zeroInput (I : Input) : Input := {I with queryTime:=0}

def coefficient (P : Profile κ) : ℕ :=256*(P.allocation.D+1)

/-- Zero-query analysis retains all actual source keys and requester rows.
Only the separately charged query-time field is reset. -/
theorem zero_native (P : Profile κ) (I : Input) (n j : ℕ)
    (hj : j≤rounds P n) (hB : I.nB≤n) (hC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(J P n)) (hw : I.weightCap≤weight P n) :
    NativeBounds (k:=P.k) P.maps P.output (zeroInput I)
      n (n^κ) κ (2^(J P n)) (coefficient P) P.allocation.E j := by
  refine ⟨hB,hC,hO,?_,Nat.zero_le _⟩
  exact WeightedGlobalUniformQueryTime.allocated_word P.maps P.allocation (zeroInput I) hj hB hC hO hw

/-- Every phase's allocated source dimensions and physical requester count
satisfy the native runtime model. -/
theorem base (P : Profile κ) (n free j : ℕ) (A B C : List ℤ)
    (hj : j≤rounds P n) (hA : A.length≤n) (hB : B.length≤n) (hC : C.length≤n) :
    NativeBounds (k:=P.k) P.maps P.output (zeroInput (input P n free A B C))
      n (n^κ) κ (2^(J P n)) (coefficient P) P.allocation.E j := by
  apply zero_native P _ n j hj hB hC (Nat.mul_le_mul_right _ hA) le_rfl

/-- Actual append outputs may have arbitrary repeated native keys; they do
not alter the counted source sizes or allocated coefficient bounds. -/
theorem source (P : Profile κ) (I : Input) (A : Inputs) (n j seed : ℕ)
    (D : Data (config P.p j I A seed))
    (hj : j≤rounds P n) (hB : I.nB≤n) (hC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(J P n)) (hw : I.weightCap≤weight P n) :
    NativeBounds (k:=P.k) P.maps P.output (zeroInput (sourceInput I A seed D))
      n (n^κ) κ (2^(J P n)) (coefficient P) P.allocation.E j := by
  exact zero_native P (sourceInput I A seed D) n j hj hB hC hO hw

/-- Runtime source bounds remain valid after actual singleton compaction
and the exact selected-hash re-encoding of the original values. -/
theorem selected (P : Profile κ) (n free j : ℕ) (A B C : List ℤ)
    (H : (TernarySignedReduction.Coordinate (J P n)→ZMod P.p)→ₗ[ZMod P.p] (Fin j→ZMod P.p))
    (valuesA valuesB valuesC : ℕ→ℤ) (keysB keysC : ℕ→ℕ)
    (hj : j≤rounds P n) (hA : A.length≤n) (hB : B.length≤n) (hC : C.length≤n) :
    NativeBounds (k:=P.k) P.maps P.output
      (zeroInput (WeightedGlobalArenaPostSelection.selectedInput (input P n free A B C)
        (n^κ) P.radix A.length H valuesA valuesB valuesC keysB keysC))
      n (n^κ) κ (2^(J P n)) (coefficient P) P.allocation.E j := by
  apply zero_native P _ n j hj
  · exact (LightOriginalSurvivors.length_le keysB B.length).trans hB
  · exact (LightOriginalSurvivors.length_le keysC C.length).trans hC
  · exact Nat.mul_le_mul_right _ hA
  · exact le_rfl

end ThreeSum.WeightedGlobalColoredRuntimeBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


