-- Prove2me | solution 1 for P06B_IndependentAdaptiveExactCost
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:18:48.744021+00:00
-- url     : https://prove2.me/submissions/2470eef1-af61-4185-8e2a-89cea813d9d7

import Definitions.hex_b5.hex_ac.Def_P06B_IndependentAdaptive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
open P06BFixed P06BAdaptiveRelease

private theorem localStrategy_succeeds (ρ : Assignment) :
    localGood (firstStrategy (ρ 0)) ρ := by
  by_cases h : ρ 0 = true
  · simp [localGood, firstStrategy, h, rawRestrict, residualWidth, leftClause, rightClause]
    split_ifs <;> simp
  · simp [localGood, firstStrategy, h, rawRestrict, residualWidth, leftClause, rightClause]
    split_ifs <;> simp

private theorem localStrategy_cost : ∀ b : Bool, selectedSize (firstStrategy b) = 2 := by
  decide

set_option maxRecDepth 2048 in
private theorem localGood_cost_lower (q : Selected) (ρ : Assignment)
    (h : localGood q ρ) : 2 ≤ selectedSize q := by
  have hfinite : ∀ q : Selected, selectedSize q < 2 →
      ∀ ρ : Assignment, ¬ localGood q ρ := by
    unfold localGood selectedSize rawRestrict residualWidth leftClause rightClause
    decide
  by_contra hn
  exact hfinite q (Nat.lt_of_not_ge hn) ρ h

theorem P06B_IndependentAdaptiveExactCost (t : ℕ) :
    (∀ ρ : Fin t → Assignment,
      familyGood (familyStrategy ρ) ρ ∧ familySize (familyStrategy ρ) = 2 * t) ∧
    (∀ (q : Fin t → Selected) (ρ : Fin t → Assignment),
      familyGood q ρ → 2 * t ≤ familySize q) := by
  constructor
  · intro ρ
    constructor
    · intro i
      exact localStrategy_succeeds (ρ i)
    · simp [familySize, familyStrategy, localStrategy_cost, Nat.mul_comm]
  · intro q ρ h
    calc
      2 * t = ∑ _i : Fin t, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin t, selectedSize (q i) :=
        Finset.sum_le_sum (fun i _ => localGood_cost_lower (q i) (ρ i) (h i))

#print axioms P06B_IndependentAdaptiveExactCost

theorem solution (t : ℕ) :
    (∀ ρ : Fin t → Assignment,
      familyGood (familyStrategy ρ) ρ ∧ familySize (familyStrategy ρ) = 2 * t) ∧
    (∀ (q : Fin t → Selected) (ρ : Fin t → Assignment),
      familyGood q ρ → 2 * t ≤ familySize q) :=
  P06B_IndependentAdaptiveExactCost t

#print axioms solution
