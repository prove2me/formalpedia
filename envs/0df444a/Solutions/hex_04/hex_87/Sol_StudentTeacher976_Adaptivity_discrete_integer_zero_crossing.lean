-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.discrete_integer_zero_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:23:01.592184+00:00
-- url     : https://prove2.me/submissions/55448167-3398-4cc3-94fe-3b81aedf2ddb

import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.DiscreteIntegerZeroCrossing

/-- The source's discrete intermediate-value step, with the exact no-skip condition. -/
theorem exists_zero (f : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b)
    (ha : 0 ≤ f a) (hb : f b ≤ 0)
    (hstep : ∀ k : ℕ, a ≤ k → k < b → 0 < f k → 0 ≤ f (k+1)) :
    ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ f k = 0 := by
  by_cases hzero : f a = 0
  · exact ⟨a,le_rfl,hab,hzero⟩
  have hapos : 0 < f a := lt_of_le_of_ne ha (Ne.symm hzero)
  have hex : ∃ k : ℕ, a ≤ k ∧ f k ≤ 0 := ⟨b,hab,hb⟩
  let k := Nat.find hex
  have hk : a ≤ k ∧ f k ≤ 0 := Nat.find_spec hex
  have hkb : k ≤ b := Nat.find_min' hex ⟨hab,hb⟩
  have hak : a < k := by
    have hne : a ≠ k := by
      intro he
      have ht := hk.2
      rw [←he] at ht
      omega
    exact lt_of_le_of_ne hk.1 hne
  have hprev : a ≤ k-1 := by omega
  have hprevlt : k-1 < k := by omega
  have hprevpos : 0 < f (k-1) := by
    have hnot := Nat.find_min hex hprevlt
    change ¬ (a ≤ k-1 ∧ f (k-1) ≤ 0) at hnot
    exact lt_of_not_ge (fun hnonpos => hnot ⟨hprev,hnonpos⟩)
  have hnonneg := hstep (k-1) hprev (by omega) hprevpos
  have hnext : k-1+1 = k := by omega
  rw [hnext] at hnonneg
  exact ⟨k,hk.1,hkb,le_antisymm hk.2 hnonneg⟩
end StudentTeacher976.Adaptivity.DiscreteIntegerZeroCrossing
end

section
open StudentTeacher976.Adaptivity
theorem solution (f : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b)
    (ha : 0 ≤ f a) (hb : f b ≤ 0)
    (hstep : ∀ k : ℕ, a ≤ k → k < b → 0 < f k → 0 ≤ f (k+1)) :
    ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ f k = 0 := DiscreteIntegerZeroCrossing.exists_zero f a b hab ha hb hstep
end
