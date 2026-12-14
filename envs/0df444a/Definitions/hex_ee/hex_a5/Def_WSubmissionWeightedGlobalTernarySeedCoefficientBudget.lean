-- Prove2me | Definitions.hex_ee.hex_a5.Def_WSubmissionWeightedGlobalTernarySeedCoefficientBudget
-- name    : WSubmissionWeightedGlobalTernarySeedCoefficientBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:52:37.19428+00:00
-- url     : https://prove2.me/theorems/eea52e9d-c667-5fae-841e-760eebfd2cb5
-- title:
--   W module Submission.Weighted.Global.TernarySeedCoefficientBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_f1.hex_a5.Def_WSubmissionWeightedGlobalTernaryActualPrefixRuntime
import Definitions.hex_50.hex_07.Def_WSubmissionThreeSumLightTernaryWantedBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalSeedCoefficientBudget
open WeightedGlobalActualPrefixRuntime
set_option maxHeartbeats 6000000

/-- The actual signed row hash has linear digit-length cost at fixed
native prime and signed digit bound. -/
theorem hash_linear (J p B : ℕ) :
    LightSignedRowHash.time (J+2) p B+120≤
      (596+80*p*(p+B))*(J+1) := by
  unfold LightSignedRowHash.time LightReportingAffine.time LightNaturalDot.reducedTime
    LightNaturalDot.time LightBooleanDot.time
  nlinarith [Nat.zero_le (p*(p+B)*J)]

/-- Only the logarithm of the full signed-target envelope enters each
wanted DFS node, so all prefix overhead remains quadratic in J. -/
theorem wanted_quadratic (p A J j : ℕ) (hj : j≤J) :
    (LightTernaryWantedCanonical.overhead p (A*(p+1)^j)+
      LightTernaryWantedCanonical.stepCost (A*(p+1)^j)+40)*(j+1)≤
      (1000*(A+2*p+4))*(J+1)^2 := by
  have hA : A≤2^A := (Nat.lt_two_pow_self).le
  have hP : p+1≤2^(p+1) := (Nat.lt_two_pow_self).le
  have hv : A*(p+1)^j≤2^(A+(p+1)*j) := by
    calc
      _≤2^A*(2^(p+1))^j := Nat.mul_le_mul hA (Nat.pow_le_pow_left hP j)
      _=_ := by rw [←pow_mul,←pow_add]
  have hn := LightTernaryWantedBudget.node_budget p (A*(p+1)^j) (A+(p+1)*j) hv
  have hlin : p+(A+(p+1)*j)+3≤(A+2*p+4)*(J+1) := by nlinarith
  have hlin' := hn.trans (Nat.mul_le_mul_left 1000 hlin)
  have hh := Nat.mul_le_mul hlin' (Nat.add_le_add_right hj 1)
  nlinarith only [hh]

/-- The complete real per-seed coefficient is polynomial in digit length,
uniformly over every prefix. No signed target or hash call is unit-cost. -/
theorem seed_coefficient_polynomial (K p B A : ℕ) :
    ∃ C d : ℕ, ∀J j, j≤J→
      seedCoefficient K J p B (A*(p+1)^j) j≤C*(J+1)^d := by
  obtain ⟨T,e,hT⟩ := tensor_coefficient_polynomial K
  let d:=max 2 e
  let H:=596+80*p*(p+B)
  let W:=1000*(A+2*p+4)
  refine ⟨11000+H+W+T,d,fun J j hj=>?_⟩
  have hbase : 1≤J+1 := by omega
  have h1 : 1≤(J+1)^d := Nat.one_le_pow _ _ hbase
  have hlin : J+1≤(J+1)^d := by
    simpa only [pow_one] using Nat.pow_le_pow_right hbase (show 1≤d by dsimp [d]; omega)
  have hquad : (J+1)^2≤(J+1)^d := Nat.pow_le_pow_right hbase (le_max_left _ _)
  have hten : (J+1)^e≤(J+1)^d := Nat.pow_le_pow_right hbase (le_max_right _ _)
  have hh := (hash_linear J p B).trans (Nat.mul_le_mul_left H hlin)
  have hw := (wanted_quadratic p A J j hj).trans (Nat.mul_le_mul_left W hquad)
  have ht := (hT J).trans (Nat.mul_le_mul_left T hten)
  have hc := Nat.mul_le_mul_left 11000 hlin
  unfold seedCoefficient
  dsimp only [H,W] at hh hw ⊢
  nlinarith only [hh,hw,ht,hc]

end ThreeSum.WeightedGlobalSeedCoefficientBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


