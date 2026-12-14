-- Prove2me | Definitions.hex_ed.hex_8d.Def_WSubmissionWeightedGlobalTernaryMomentChannelResources
-- name    : WSubmissionWeightedGlobalTernaryMomentChannelResources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:47:54.126201+00:00
-- url     : https://prove2.me/theorems/ed8db77c-3cec-5d37-9907-b231d9694c16
-- title:
--   W module Submission.Weighted.Global.TernaryMomentChannelResources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_8b.hex_a6.Def_WSubmissionWeightedGlobalTernaryMomentDetectorResources
import Definitions.hex_3e.hex_e1.Def_WSubmissionWeightedGlobalTernaryPhysicalPairWordBounds
import Definitions.hex_47.hex_17.Def_WSubmissionThreeSumTernaryMomentSchedule
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Fixed-degree arithmetic guards for every reporting channel, derived
from actual original source magnitudes and the literal pair-mass bound. -/
noncomputable section
namespace ThreeSum.WeightedGlobalMomentChannelResources
open WeightedGlobalMomentWeightBounds WeightedGlobalNativeMomentBounds StageBounds

def scoreBound (B U K : ℕ) : ℕ :=B*leftBound U K*rightBound U K
def coefficient (K : ℕ) : ℕ :=
  1+2*(2^K+1)*2^K+3+2*(TernaryMomentSchedule.channels (K+1)).length*2^K+(K+1)+10
def need (B U K : ℕ) : Light.Need :=
  ⟨coefficient K*(B+1)*(U+1)^(2*K+1),0,0⟩

theorem score_abs_le {N B U K k j : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (left right : ℕ→ℤ) (hpairs : pairBound S*2^N≤B)
    (hleft : ∀ i<S.left.NL, |left i|≤(U : ℤ))
    (hright : ∀ i<S.right.NL, |right i|≤(U : ℤ)) (hk : k≤K) (hj : j≤k) (i : ℕ) :
    |LightWeightedGlobalMomentChannelFactory.score S left right k j i|≤(scoreBound B U K : ℤ) := by
  have hs := WeightedGlobalPhysicalPairWordBounds.weighted_abs_le_caps S
    (LightWeightedGlobalMomentChannelFactory.leftWeights k j left)
    (LightWeightedGlobalMomentChannelFactory.rightWeights k j right) i
    (fun a ha => left_bound (left a) (hleft a ha) hk hj)
    (fun a ha => right_bound (right a) (hright a ha) hk)
  have hm := Nat.mul_le_mul_right (rightBound U K)
    (Nat.mul_le_mul_right (leftBound U K) hpairs)
  exact hs.trans (by exact_mod_cast hm)

theorem base_bounds (U K : ℕ) :
    U≤(U+1)^(2*K+1) ∧ (U+1)^K≤(U+1)^(2*K+1) ∧
      (U+2)^K≤2^K*(U+1)^(2*K+1) := by
  have hbase : 1≤U+1 := by omega
  have hp := Nat.pow_le_pow_right hbase (show K≤2*K+1 by omega)
  have hU : U+1≤(U+1)^(2*K+1) := by
    simpa using Nat.pow_le_pow_right hbase (show 1≤2*K+1 by omega)
  refine ⟨by omega,hp,?_⟩
  calc
    _≤(2*(U+1))^K := Nat.pow_le_pow_left (by omega) _
    _=2^K*(U+1)^K := mul_pow _ _ _
    _≤_ := Nat.mul_le_mul_left _ hp

theorem left_word_le (B U K : ℕ) : leftWord U K≤(need B U K).word := by
  obtain ⟨hU,hp,h2⟩ := base_bounds U K
  have hm := Nat.mul_le_mul_left (2*(2^K+1)) h2
  have hc : 1+2*(2^K+1)*2^K≤coefficient K*(B+1) := by
    have hB : coefficient K≤coefficient K*(B+1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold coefficient at *
    omega
  have hc' := Nat.mul_le_mul_right ((U+1)^(2*K+1)) hc
  dsimp [leftWord,need]
  nlinarith only [hU,hm,hc']

theorem right_word_le (B U K : ℕ) : rightWord U K≤(need B U K).word := by
  obtain ⟨hU,hp,h2⟩ := base_bounds U K
  have hc : 3≤coefficient K*(B+1) := by
    have hB : coefficient K≤coefficient K*(B+1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold coefficient at *
    omega
  have hc' := Nat.mul_le_mul_right ((U+1)^(2*K+1)) hc
  dsimp [rightWord,need]
  nlinarith only [hU,hp,hc']

theorem add_word_le (B U K : ℕ) :
    2*((TernaryMomentSchedule.channels (K+1)).length*scoreBound B U K)≤(need B U K).word := by
  have hp := Nat.pow_le_pow_right (show 1≤U+1 by omega) (show 2*K≤2*K+1 by omega)
  have hc : 2*(TernaryMomentSchedule.channels (K+1)).length*2^K≤coefficient K := by
    unfold coefficient
    omega
  have hb := Nat.mul_le_mul hc (show B≤B+1 by omega)
  have hh := Nat.mul_le_mul hb hp
  calc
    _=(2*(TernaryMomentSchedule.channels (K+1)).length*2^K*B)*(U+1)^(2*K) := by
      simp only [scoreBound,leftBound,rightBound,two_mul,pow_add]
      ring
    _≤_ := hh

theorem terms_word_le (B U K : ℕ) : K+1≤(need B U K).word := by
  have hc : K+1≤coefficient K := by unfold coefficient; omega
  have hB : coefficient K≤coefficient K*(B+1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (hc.trans hB).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))

theorem polyNeed {B : ℕ→ℕ} {a : ℝ} (hB : PowerBound B a) (K : ℕ) :
    Light.PolyNeed (fun n U => need (B n) U K) := by
  let q := max a 0
  have hb : PowerBound B q := hB.mono_exponent (le_max_left _ _)
  have h1 : PowerBound (fun n => B n+1) q :=
    hb.add_same ((PowerBound.const 1).mono_exponent (le_max_right _ _))
  have hc : PowerBound (fun n => coefficient K*(B n+1)) q := by
    simpa using (PowerBound.const (coefficient K)).mul h1
  apply PolynomialResources.polyNeed_of_envelope hc (2*K+1)
  · intro n U
    exact le_rfl
  · intro n U
    exact Nat.zero_le _
  · intro n U
    exact Nat.zero_le _

end ThreeSum.WeightedGlobalMomentChannelResources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


