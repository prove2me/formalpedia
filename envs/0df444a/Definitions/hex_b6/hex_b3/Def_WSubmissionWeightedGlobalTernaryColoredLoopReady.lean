-- Prove2me | Definitions.hex_b6.hex_b3.Def_WSubmissionWeightedGlobalTernaryColoredLoopReady
-- name    : WSubmissionWeightedGlobalTernaryColoredLoopReady
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:52:10.579665+00:00
-- url     : https://prove2.me/theorems/b6b3b957-f420-5086-9dff-74449521f5d5
-- title:
--   W module Submission.Weighted.Global.TernaryColoredLoopReady
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_34.hex_3c.Def_WSubmissionWeightedGlobalTernaryColoredLoopSetup
import Definitions.hex_46.hex_ee.Def_WSubmissionWeightedGlobalTernaryColoredLoopAllocation
import Definitions.hex_f7.hex_fd.Def_WSubmissionWeightedGlobalTernaryArenaLoop
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredLoopSetup
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalConcreteProfile WeightedGlobalLocalParameters WeightedGlobalArenaSelectedSigned
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {κ : ℕ}

/-- Concrete readiness from actual preprocessing reads and fixed profile
mathematics. No phase execution or selected-row oracle is assumed. -/
theorem ready (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (μ : ℕ→ℤ)
    [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
    {lim : Limits} {depth : ℕ}
    (hw : (WeightedGlobalArenaAllocationResources.need P.allocation n (n^κ)).Ok lim
      (input P n free A B C).free (depth+2))
    (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (hinputs : WeightedGlobalArenaFixedParameters.InputGuards P.K P.m P.radix κ n)
    (horiginal : WeightedGlobalArenaPrefixInputs.Originals (input P n free A B C) (arrays P n free menu A B C)
      (q P n*q P n) P.radix P.radix n
      (WeightedGlobalComputedExtensionMenu.functional (p:=P.p) (c:=c) (dim_pos P n))
      (WeightedGlobalArenaFamilyBudget.seedAt (WeightedGlobalComputedExtensionMenu.seeds (p:=P.p) (d:=dim P n) (c:=c)))
      (left (n^κ) P.radix (J P n) (fun i=>B.getD i 0))
      (right (n^κ) P.radix (J P n) (fun i=>C.getD i 0))
      (requester (n^κ) P.radix (J P n) (fun i=>A.getD i 0)) μ) :
    WeightedGlobalArenaLoop.Ready (setup P n free menu c A B C μ) lim depth := by
  have hp9 : 9<P.p := P.primeLarge
  have hbp : P.radix≤P.p := by have hh : 2*P.radix<P.p:=P.basePrime;omega
  have hs:=field_sizes P n c
  have hc:=WeightedGlobalColoredLoopAllocation.control_words P n free A B C hw
  have htag:=P.tag_bound
  refine {
    hardware:=hw
    capacity:=rfl
    mpos:=P.blockPositive
    rounds:=le_rfl
    roundsPositive:=by
      exact Nat.clog_pos P.M_gt_one (by have:=hinputs.1;nlinarith)
    dimension:=rfl
    belowDimension:=hinputs.2.1.le
    leftCount:=hmeta.lengthB
    rightCount:=hmeta.lengthC
    targetCount:=Nat.mul_le_mul_right _ hmeta.lengthA
    positions:=le_rfl
    seeds:=by simp only [setup,q,dim,pow_two];exact le_rfl
    weights:=le_rfl
    tags:=htag
    weightLower:=?_
    prefixAt:=rfl
    family:=P.F_gt_one
    locals:=P.local_nonempty
    queryTime:=?_
    originals:=horiginal
    prepareEnvelope:=?_
    selectorWord:=?_
    budgets:=budgets P n free menu c A B C μ hmeta hinputs
    ellNonzero:=WeightedGlobalComputedExtensionMenu.functional_ne_zero (dim_pos P n)
    prime:=by change 3≤P.p;omega
    leftBound:=fun i t=>left_bound P.radix_gt_one (fun i=>B.getD i 0) i t.val
    rightBound:=fun i t=>right_bound P.radix_gt_one (fun i=>C.getD i 0) i t.val
    leftNonneg:=fun i t=>signed_nonnegative hbp (left_bound P.radix_gt_one (fun i=>B.getD i 0) i t.val)
    rightNonneg:=fun i t=>signed_nonnegative hbp (right_bound P.radix_gt_one (fun i=>C.getD i 0) i t.val)
    targetNonneg:=fun i t=>signed_nonnegative hbp (requester_bound P.radix_gt_one (fun i=>A.getD i 0) i t.val)
    leftInjective:=left_injective P n A B C hmeta hinputs
    rightInjective:=right_injective P n A B C hmeta hinputs
    minor:=by simpa only [setup,←two_mul,Profile.radix,Profile.p] using P.minor
    fieldSize1:=hs.1
    fieldSize:=hs.2
    threshold:=WeightedGlobalCoverCapParameters.rawThreshold_pos _ _ _
    nonempty:=?_
    roundsWord:=hc.1
    powerWords:=hc.2 }
  · change P.radix^2≤weight P n
    have hh:=Nat.pow_le_pow_left htag 2
    unfold weight WeightedGlobalArenaPrefixFootprints.weight
    omega
  · intro j hj
    exact query_time P n free A B C (j+1) (by change j<rounds P n at hj;omega)
  · intro j hj
    exact WeightedGlobalColoredLoopAllocation.prepare_envelope P n free A B C hmeta.lengthA j hj
  · intro j hj
    exact WeightedGlobalColoredLoopAllocation.selector_word P n free A B C hmeta.lengthA hw j hj
  · change 1≤(WeightedGlobalGoodOutputCatalog.raws P.maps P.threshold).length
    rw [WeightedGlobalGoodOutputCatalog.raws_length]
    exact WeightedGlobalExecutableParameters.output_nonempty P.K_pos P.blockPositive P.k_pos

end ThreeSum.WeightedGlobalColoredLoopSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


