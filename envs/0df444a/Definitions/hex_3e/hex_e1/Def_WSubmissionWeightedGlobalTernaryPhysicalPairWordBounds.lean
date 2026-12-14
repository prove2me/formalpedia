-- Prove2me | Definitions.hex_3e.hex_e1.Def_WSubmissionWeightedGlobalTernaryPhysicalPairWordBounds
-- name    : WSubmissionWeightedGlobalTernaryPhysicalPairWordBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:47:22.986719+00:00
-- url     : https://prove2.me/theorems/3ee11ddc-8e1f-57f2-9e43-9050b6aa941d
-- title:
--   W module Submission.Weighted.Global.TernaryPhysicalPairWordBounds
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_78.hex_62.Def_WSubmissionWeightedGlobalTernaryNativeMomentBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Shared signed-weight bounds for both actual moment channels and actual
fourth-tensor channels of the source/count host. -/
noncomputable section
namespace ThreeSum.WeightedGlobalPhysicalPairWordBounds
open Finset WeightedGlobalNativePairMoments WeightedGlobalNativeMomentBounds
open scoped BigOperators

def weighted {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (leftWeight rightWeight : ℕ→ℤ) (i : ℕ) : ℤ :=
  TernaryConvolution.factorial (S.front.Q i)*
    TernaryWeightedPhysicalSources.pairWeight
      (leftSet S i) (rightSet S i) (leftWord S) (rightWord S)
      (fun pair => leftWeight pair.1) (fun pair => rightWeight pair.1) (S.front.Q i)

theorem weighted_as_pairs {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (leftWeight rightWeight : ℕ→ℤ) (i : ℕ) :
    weighted S leftWeight rightWeight i=
      ∑ p : Pair S i, mass S i p*leftWeight p.val.1.1*rightWeight p.val.2.1 := by
  classical
  unfold weighted TernaryWeightedPhysicalSources.pairWeight
  have hs := TernaryPhysicalTensorChannels.sum_records (leftSet S i) (rightSet S i)
    (leftWord S) (rightWord S) (S.front.Q i) (fun p => leftWeight p.1.1*rightWeight p.2.1)
  calc
    _=TernaryConvolution.factorial (S.front.Q i)*
        ∑ p : Pair S i, leftWeight p.val.1.1*rightWeight p.val.2.1 :=
      congrArg (fun z : ℤ => TernaryConvolution.factorial (S.front.Q i)*z) hs.symm
    _=_ := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro p hp
      dsimp only [mass]
      ring

theorem weighted_abs_le {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (leftWeight rightWeight : ℕ→ℤ) (i : ℕ)
    (hL : ∀ a<S.left.NL, |leftWeight a|≤(S.left.weightU : ℤ))
    (hR : ∀ a<S.right.NL, |rightWeight a|≤(S.right.weightU : ℤ)) :
    |weighted S leftWeight rightWeight i|≤(scoreBound S : ℤ) := by
  classical
  rw [weighted_as_pairs]
  have hterm (p : Pair S i) : |mass S i p*leftWeight p.val.1.1*rightWeight p.val.2.1|≤
      (2 : ℤ)^N*S.left.weightU*S.right.weightU := by
    rw [abs_mul,abs_mul]
    have hp := indices_lt p
    have hm : |mass S i p|≤(2 : ℤ)^N := by
      rw [abs_of_pos (mass_positive S i p)]
      exact factorial_le _
    exact mul_le_mul (mul_le_mul hm (hL _ hp.1) (abs_nonneg _) (by positivity))
      (hR _ hp.2) (abs_nonneg _) (by positivity)
  have hs : |∑ p : Pair S i, mass S i p*leftWeight p.val.1.1*rightWeight p.val.2.1|≤
      (Fintype.card (Pair S i) : ℤ)*((2 : ℤ)^N*S.left.weightU*S.right.weightU) := by
    calc
      _≤∑ p : Pair S i, |mass S i p*leftWeight p.val.1.1*rightWeight p.val.2.1| := abs_sum_le_sum_abs _ _
      _≤∑ _p : Pair S i, (2 : ℤ)^N*S.left.weightU*S.right.weightU := sum_le_sum (fun p hp => hterm p)
      _=_ := by simp
  have hc : (Fintype.card (Pair S i) : ℤ)≤(pairBound S : ℤ) := by exact_mod_cast pair_card_le S i
  have hm := mul_le_mul_of_nonneg_right hc
    (show (0 : ℤ)≤2^N*S.left.weightU*S.right.weightU by positivity)
  unfold scoreBound
  push_cast
  exact hs.trans (by nlinarith only [hm])

theorem weighted_abs_le_of_seed {N d boundary : ℕ} {lim : Light.Limits}
    (S : WeightedSourceCountExecutionFactory.Setup N) (μ : ℕ→ℤ)
    (leftWeight rightWeight : ℕ→ℤ) (i : ℕ)
    (H : WeightedSourceCountExecutionFactory.Seed S lim d boundary μ leftWeight rightWeight) :
    |weighted S leftWeight rightWeight i|≤(scoreBound S : ℤ) :=
  weighted_abs_le S leftWeight rightWeight i H.left.hweightBound H.right.hweightBound

/-- Independent numeric caps allow the final caller to choose uniform
source-weight bounds before constructing the per-channel source setups. -/
theorem weighted_abs_le_caps {N U V : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (leftWeight rightWeight : ℕ→ℤ) (i : ℕ)
    (hL : ∀ a<S.left.NL, |leftWeight a|≤(U : ℤ))
    (hR : ∀ a<S.right.NL, |rightWeight a|≤(V : ℤ)) :
    |weighted S leftWeight rightWeight i|≤(pairBound S*2^N*U*V : ℕ) := by
  classical
  rw [weighted_as_pairs]
  have hterm (p : Pair S i) : |mass S i p*leftWeight p.val.1.1*rightWeight p.val.2.1|≤
      (2 : ℤ)^N*U*V := by
    rw [abs_mul,abs_mul]
    have hp := indices_lt p
    have hm : |mass S i p|≤(2 : ℤ)^N := by
      rw [abs_of_pos (mass_positive S i p)]
      exact factorial_le _
    exact mul_le_mul (mul_le_mul hm (hL _ hp.1) (abs_nonneg _) (by positivity))
      (hR _ hp.2) (abs_nonneg _) (by positivity)
  have hs : |∑ p : Pair S i, mass S i p*leftWeight p.val.1.1*rightWeight p.val.2.1|≤
      (Fintype.card (Pair S i) : ℤ)*((2 : ℤ)^N*U*V) := by
    calc
      _≤∑ p : Pair S i, |mass S i p*leftWeight p.val.1.1*rightWeight p.val.2.1| := abs_sum_le_sum_abs _ _
      _≤∑ _p : Pair S i, (2 : ℤ)^N*U*V := sum_le_sum (fun p hp => hterm p)
      _=_ := by simp
  have hc : (Fintype.card (Pair S i) : ℤ)≤(pairBound S : ℤ) := by exact_mod_cast pair_card_le S i
  have hm := mul_le_mul_of_nonneg_right hc (show (0 : ℤ)≤2^N*U*V by positivity)
  push_cast
  exact hs.trans (by nlinarith only [hm])

end ThreeSum.WeightedGlobalPhysicalPairWordBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


