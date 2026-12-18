-- Prove2me | solution 1 for ChoresWMMS.property_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:09:39.715575+00:00
-- url     : https://prove2.me/submissions/43292197-6801-4238-a4b9-911be3a84fd0

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS
open Finset

namespace P1

lemma weight_pos (k j : ℕ) : 0 < T4.weight k j := by
  unfold T4.weight; split_ifs <;> positivity

lemma cost_nonneg (k j : ℕ) (x : T4Item k) : 0 ≤ T4.cost k j x := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp only [T4.cost] <;> split_ifs <;>
    first | positivity | (have := weight_pos k j; positivity) |
      (have := weight_pos k (g.val + 2); positivity)

lemma pair_le_one {N M : Type} [Fintype N] [DecidableEq N] (X : FractionalAllocation N M)
    (a b : N) (hab : a ≠ b) (x : M) : X.f a x + X.f b x ≤ 1 := by
  rw [← X.sum_one x, ← Finset.sum_pair (f := fun c => X.f c x) hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun c _ _ => X.nonneg c x)

end P1

end ChoresWMMS

open ChoresWMMS ChoresWMMS.P1 Finset in
theorem solution (k : ℕ) [NeZero k] (X : FractionalAllocation (T4Agent k) (T4Item k))
    (i : ℕ) (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)) (hg : g.val + 2 = i)
    (hp : T4.tSize k i ≤ p.val) (a' b : T4Agent k) (ha' : T4.agentGroup a' ≠ i)
    (hb : T4.agentGroup b = i) :
    ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ c, fracCost (thm4Instance k) X' c ≤ fracCost (thm4Instance k) X c) ∧
      X'.f a' (Sum.inr ⟨g, Sum.inl p⟩) = 0 ∧
      X'.f b (Sum.inr ⟨g, Sum.inl p⟩) =
        X.f b (Sum.inr ⟨g, Sum.inl p⟩) + X.f a' (Sum.inr ⟨g, Sum.inl p⟩) ∧
      (∀ c x, ((c ≠ a' ∧ c ≠ b) ∨ x ≠ Sum.inr ⟨g, Sum.inl p⟩) → X'.f c x = X.f c x) := by
  classical
  set e : T4Item k := Sum.inr ⟨g, Sum.inl p⟩ with he
  have hab : a' ≠ b := by intro h; rw [h] at ha'; exact ha' hb
  set s := X.f a' e with hs
  have hs0 : 0 ≤ s := X.nonneg _ _
  let F : T4Agent k → T4Item k → ℝ := fun c x =>
    X.f c x + (if x = e then s * ((if c = b then 1 else 0) - (if c = a' then 1 else 0)) else 0)
  have hF : ∀ c x, F c x =
      if c = a' ∧ x = e then 0 else if c = b ∧ x = e then X.f b e + s else X.f c x := by
    intro c x
    simp only [F]
    by_cases h1 : c = a'
    · subst h1
      by_cases h2 : x = e
      · subst h2; simp [hab, hs]
      · simp [h2]
    · by_cases h1' : c = b
      · subst h1'
        by_cases h2 : x = e
        · subst h2; simp [h1]
        · simp [h2]
      · simp [h1, h1']
  have P1 : ∀ c x, 0 ≤ F c x := by
    intro c x; rw [hF]
    split_ifs
    · exact le_rfl
    · linarith [X.nonneg b e]
    · exact X.nonneg _ _
  have P2 : ∀ c x, F c x ≤ 1 := by
    intro c x; rw [hF]
    have := pair_le_one X a' b hab e
    split_ifs
    · norm_num
    · linarith
    · exact X.le_one _ _
  have P3 : ∀ x, ∑ c, F c x = 1 := by
    intro x
    simp only [F, Finset.sum_add_distrib, X.sum_one]
    by_cases h2 : x = e
    · subst h2
      simp [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    · simp [h2]
  refine ⟨⟨F, P1, P2, P3⟩, ?_, ?_, ?_, ?_⟩
  · intro c
    have hcost : fracCost (thm4Instance k) ⟨F, P1, P2, P3⟩ c = fracCost (thm4Instance k) X c
        + (thm4Instance k).v c e * (s * ((if c = b then 1 else 0) - (if c = a' then 1 else 0))) := by
      simp only [fracCost, F, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hcost]
    have hvb : (thm4Instance k).v b e = 0 := by
      show T4.cost k (T4.agentGroup b) e = 0
      rw [hb, he]; simp only [T4.cost]
      rw [if_neg (by omega), if_pos hg, if_neg (by omega)]
    have hva : 0 ≤ (thm4Instance k).v a' e := cost_nonneg k (T4.agentGroup a') e
    by_cases h1 : c = a'
    · subst h1
      simp only [hab, if_true, if_false]
      nlinarith
    · by_cases h2 : c = b
      · subst h2; simp [hvb]
      · simp [h1, h2]
  · show F a' e = 0
    rw [hF]; simp
  · show F b e = X.f b e + s
    rw [hF]; simp [Ne.symm hab]
  · intro c x hx
    show F c x = X.f c x
    rw [hF]
    rcases hx with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · simp [h]
