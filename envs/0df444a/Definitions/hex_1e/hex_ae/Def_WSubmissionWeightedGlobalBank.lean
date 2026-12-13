-- Prove2me | Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
-- name    : WSubmissionWeightedGlobalBank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:22:49.119277+00:00
-- url     : https://prove2.me/theorems/1eaef310-bb03-500f-b928-c9890cf8668b
-- title:
--   W module Submission.Weighted.GlobalBank
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_b2.hex_99.Def_WSubmissionWeightedNearBankEnumeration
import Definitions.hex_52.hex_25.Def_WSubmissionWeightedFrozenQueryCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Global caller vocabulary: ordinary homogeneous rank and weighted storage
cost remain different functions. Only storage sets and deficits use weights.
-/
namespace ThreeSum.WeightedGlobalBank
open TernaryJointType
abbrev rank {N : ℕ} (R : TritWord N) : ℕ := TernaryBank.rank R
abbrev Below {N : ℕ} (R Q : TritWord N) : Prop := TernaryBank.Below R Q
abbrev cacheCost {N : ℕ} (R : TritWord N) : ℕ := WeightedBankEnumeration.cacheCost R
abbrev bank (N T : ℕ) := WeightedBankEnumeration.bank N T
abbrev deficit {N : ℕ} (Q R : TritWord N) := WeightedNearBankEnumeration.deficit Q R
abbrev nearWords {N : ℕ} (Q : TritWord N) (D : ℕ) := WeightedNearBankEnumeration.nearWords Q D

@[simp] theorem mem_bank {N T : ℕ} {R : TritWord N} : R∈bank N T ↔ cacheCost R≤T :=
  WeightedBankEnumeration.mem_bank
@[simp] theorem mem_nearWords {N D : ℕ} {R Q : TritWord N} :
    R∈nearWords Q D ↔ Below R Q ∧ deficit Q R≤D := WeightedNearBankEnumeration.mem_nearWords
theorem bank_card_le (N T : ℕ) : (bank N T).card≤3^N :=
  (Finset.card_le_univ _).trans_eq (by simp [TritWord,Fintype.card_fun])
theorem rank_mono {N : ℕ} {R Q : TritWord N} (h : Below R Q) : rank R≤rank Q := TernaryBank.rank_mono h
theorem cost_add_deficit {N : ℕ} {R Q : TritWord N} (h : Below R Q) :
    cacheCost R+deficit Q R=cacheCost Q :=
  WeightedCache.cost_add_deficit WeightedCache.concrete_cost_mono h

theorem bank_card_gibbs (N T : ℕ) (y : ℝ) (hy : 0≤y) (hy1 : y≤1) :
    (bank N T).card*y^T≤(1+y^1705524319087108937388754+y^3413539902549447179746664)^N := by
  simpa only [WeightedBankEnumeration.codes_length_eq_bank_card] using
    WeightedBankEnumeration.codes_length_gibbs N T y hy hy1

theorem nearWords_card_gibbs_counts {N : ℕ} (Q : TritWord N) (D : ℕ)
    (z : ℝ) (hz : 0≤z) (hz1 : z≤1) :
    (nearWords Q D).card*z^D≤(1+z^1705524319087108937388754)^digitCount Q 1*(1+z^1708015583462338242357910+z^3413539902549447179746664)^digitCount Q 2 := by
  have h := WeightedNearBankEnumeration.codes_length_gibbs Q D z hz hz1
  rwa [WeightedNearBankEnumeration.codes_length_eq_nearWords_card,
    WeightedFrozenQueryCost.polynomial_product_counts] at h
end ThreeSum.WeightedGlobalBank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


