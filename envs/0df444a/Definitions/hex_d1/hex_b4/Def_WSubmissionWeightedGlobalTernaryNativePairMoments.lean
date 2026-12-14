-- Prove2me | Definitions.hex_d1.hex_b4.Def_WSubmissionWeightedGlobalTernaryNativePairMoments
-- name    : WSubmissionWeightedGlobalTernaryNativePairMoments
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:54:20.102537+00:00
-- url     : https://prove2.me/theorems/d1b4186a-9c80-5828-a8c7-612eb08abae7
-- title:
--   W module Submission.Weighted.Global.TernaryNativePairMoments
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_01.hex_f3.Def_WSubmissionWeightedGlobalLightTernaryMomentChannelFactory
import Definitions.hex_ba.hex_00.Def_WSubmissionThreeSumTernaryPhysicalTensorChannels
import Definitions.hex_c5.hex_a6.Def_WSubmissionThreeSumTernaryPhysicalMomentSupport
import Definitions.hex_43.hex_05.Def_WSubmissionThreeSumTernaryPairedSupport
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! The literal pair type and positive measure computed by the actual moment
driver. Native dictionary multiplicities and original duplicates are retained. -/
noncomputable section
namespace ThreeSum.WeightedGlobalNativePairMoments
open Finset TernaryJointType
open scoped BigOperators

def leftSet {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (i : ℕ) :=
  TernarySourceHostModel.channel S.left.records S.left.group (S.front.group i)
def rightSet {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (i : ℕ) :=
  TernarySourceHostModel.channel S.right.records S.right.group (S.front.group i)
def leftWord {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (p : ℕ×ℕ) :=
  S.front.E.word (S.left.key p.2)
def rightWord {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (p : ℕ×ℕ) :=
  S.front.E.word (S.right.key p.2)

def pairs {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (i : ℕ) :
    Finset ((ℕ×ℕ)×(ℕ×ℕ)) :=
  TernaryPhysicalTensorChannels.records (leftSet S i) (rightSet S i)
    (leftWord S) (rightWord S) (S.front.Q i)

abbrev Pair {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (i : ℕ) : Type := pairs S i

def mode {N : ℕ} {S : WeightedSourceCountExecutionFactory.Setup N} {i : ℕ}
    (B C : ℕ→ℤ) (p : Pair S i) : ℤ := C p.val.2.1-B p.val.1.1

def mass {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (i : ℕ) (_ : Pair S i) : ℤ :=
  TernaryConvolution.factorial (S.front.Q i)

theorem mass_positive {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (i : ℕ) :
    ∀ p : Pair S i, 0<mass S i p := by
  intro p
  exact TernaryConvolution.factorial_pos _

/-- The binomial channel sum is exactly the positive physical moment,
including the query word's common, positive factorial factor. -/
theorem channel_sum {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (B C : ℕ→ℤ) (k i : ℕ) :
    (∑ j∈range (k+1), LightWeightedGlobalMomentChannelFactory.score S B C k j i)=
      ∑ p : Pair S i, mass S i p*mode B C p^k := by
  classical
  unfold LightWeightedGlobalMomentChannelFactory.score
  rw [← mul_sum]
  have hs := TernaryWeightChannels.pair_moment_channels
    (leftSet S i) (rightSet S i) (leftWord S) (rightWord S)
    (fun p => B p.1) (fun p => C p.1) (S.front.Q i) k
  simp only [TernaryWeightChannels.leftMoment_eval,TernaryWeightChannels.rightMoment_eval] at hs
  rw [show
      (∑ j∈range (k+1), TernaryWeightedPhysicalSources.pairWeight
        (TernarySourceHostModel.channel S.left.records S.left.group (S.front.group i))
        (TernarySourceHostModel.channel S.right.records S.right.group (S.front.group i))
        (fun pair => S.front.E.word (S.left.key pair.2))
        (fun pair => S.front.E.word (S.right.key pair.2))
        (fun pair => LightWeightedGlobalMomentChannelFactory.leftWeights k j B pair.1)
        (fun pair => LightWeightedGlobalMomentChannelFactory.rightWeights k j C pair.1) (S.front.Q i))=
      ∑ b∈leftSet S i, ∑ c∈rightSet S i,
        if TernaryConvolution.Adds (leftWord S b) (rightWord S c) (S.front.Q i)
          then (C c.1-B b.1)^k else 0 from hs]
  rw [← TernaryPhysicalTensorChannels.sum_records (leftSet S i) (rightSet S i)
    (leftWord S) (rightWord S) (S.front.Q i) (fun p => (C p.2.1-B p.1.1)^k),Finset.mul_sum]
  rfl

/-- The support convention in the paired-rank cap is exactly the support
consumed by the physical moment detector. -/
theorem support_eq {P : Type*} [Fintype P] (mode : P→ℤ) :
    TernaryPhysicalMomentSupport.support mode=TernaryPairedSupport.physicalSupport mode := rfl

end ThreeSum.WeightedGlobalNativePairMoments
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


