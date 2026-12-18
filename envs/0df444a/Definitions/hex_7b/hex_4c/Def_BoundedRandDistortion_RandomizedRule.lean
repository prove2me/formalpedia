-- Prove2me | Definitions.hex_7b.hex_4c.Def_BoundedRandDistortion_RandomizedRule
-- name    : BoundedRandDistortion_RandomizedRule
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:31.023704+00:00
-- url     : https://prove2.me/theorems/7b4cdc1a-948b-5c20-9cc6-c56a17d12ad2
-- title:
--   Randomized voting rules, rule distortion, support size and uniform lotteries over lists
-- statement:
--   A randomized voting rule assigns to every election with $n\ge1$ voters and $m\ge1$ candidates (finite types in the universe `Type`) a weight vector on the candidates; it is a rule when every output is a lottery. The rule has metric distortion at most $\alpha$ if its lottery has distortion at most $\alpha$ in every election. $|\mathrm{Supp}(D)|$ counts candidates of positive (nonzero) weight, and the uniform lottery over a list of candidates selects each candidate with probability proportional to its multiplicity (Remark 7.8).
-- source:
--   arXiv:2602.08871v2, Section 2.1 and Definition 2.4, PDF p. 7-9; Remark 7.8, PDF p. 39

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- A randomized voting rule (PDF p. 7): it maps every election with finitely many voters
(`n ≥ 1`) and finitely many candidates (`m ≥ 1`) to a weight vector on the candidates;
`IsRandomizedRule` requires that vector to be a probability distribution. -/
abbrev RandomizedRule : Type 1 :=
  ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C], Election V C → C → ℝ

/-- Every output of the rule is a lottery over the candidates. -/
def IsRandomizedRule (f : RandomizedRule) : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C] (E : Election V C),
    IsLottery (f V C E)

/-- Definition 2.4 (PDF p. 9): the rule `f` has metric distortion at most `α` when, in every
election, its lottery has distortion at most `α`. -/
def RuleDistortionAtMost (f : RandomizedRule) (α : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C] (E : Election V C),
    LotteryDistortionAtMost E (f V C E) α

/-- Support size `|Supp(D)|` of a lottery. -/
def supportCard {C : Type*} [Fintype C] (D : C → ℝ) : ℕ :=
  (Finset.univ.filter fun c => D c ≠ 0).card

/-- The uniform distribution over a list of candidates (with repetitions): each candidate is
selected with probability proportional to its multiplicity (Remark 7.8, PDF p. 39). -/
def listLottery {C : Type*} (l : List C) : C → ℝ :=
  fun c => (l.count c : ℝ) / (l.length : ℝ)

end BoundedRandDistortion


