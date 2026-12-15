-- Prove2me | Definitions.hex_f7.hex_46.Def_WSubmissionWeightedGlobalTernaryColoredQueryBudget
-- name    : WSubmissionWeightedGlobalTernaryColoredQueryBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:44:04.081327+00:00
-- url     : https://prove2.me/theorems/f74630ce-d377-5656-a36f-b590858919eb
-- title:
--   W module Submission.Weighted.Global.TernaryColoredQueryBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_0f.hex_04.Def_WSubmissionWeightedGlobalTernaryUniformQueryTime
import Definitions.hex_34.hex_3c.Def_WSubmissionWeightedGlobalTernaryColoredLoopSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredQueryBudget
open WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup WeightedGlobalArenaSourceSetup
open WeightedGlobalLocalParameters
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {κ : ℕ}

def coefficient (P : Profile κ) : ℕ :=
  WeightedGlobalUniformQueryTime.coefficient P.m (256*(P.allocation.D+1)) P.allocation.E κ

/-- The single time value used by the real loop is bounded uniformly in
all source values, normalized lengths, free pointers and runtime fields. -/
theorem query_time_bound (P : Profile κ) (n free : ℕ) (A B C : List ℤ)
    (hn : 1<n) (hA : A.length≤n) (hB : B.length≤n) (hC : C.length≤n) :
    (queryTime P n free A B C:ℝ)≤
      (coefficient P:ℝ)*(J P n+1:ℕ)^3*
        WeightedGlobalCountFrontendBudget.envelope P.m (rounds P n) := by
  have hword : ∀j≤WeightedGlobalCoverScale.radixLength P.m n,
      WeightedGlobalFrontendResources.eulerBound (N P.m j)
        (valueCap (r:=j) P.maps P.cap (baseInput P n free A B C))≤
      (256*(P.allocation.D+1))*(n+n^κ+1)^P.allocation.E := by
    intro j hj
    exact WeightedGlobalUniformQueryTime.allocated_word P.maps P.allocation (baseInput P n free A B C)
      hj hB hC (Nat.mul_le_mul_right _ hA) (le_refl _)
  have hh := WeightedGlobalUniformQueryTime.maximum_bound P.maps P.cap (baseInput P n free A B C)
    P.blockPositive hn (le_refl (n^κ)) hword
  change (queryTime P n free A B C:ℝ)≤
    (coefficient P:ℝ)*(WeightedGlobalCoverScale.radixLength P.m n+1:ℕ)^3*
      WeightedGlobalCountFrontendBudget.envelope P.m (rounds P n) at hh
  apply hh.trans
  have hr : WeightedGlobalCoverScale.radixLength P.m n≤J P n := by
    unfold J LightWeightedGlobalDimensions.J WeightedGlobalSignedPadding.paddedLength LightWeightedGlobalDimensions.r Profile.M
    unfold WeightedGlobalCoverScale.radixLength
    omega
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) 3)
      (Nat.cast_nonneg _)) (WeightedGlobalCountFrontendBudget.envelope_pos _ _).le

end ThreeSum.WeightedGlobalColoredQueryBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


