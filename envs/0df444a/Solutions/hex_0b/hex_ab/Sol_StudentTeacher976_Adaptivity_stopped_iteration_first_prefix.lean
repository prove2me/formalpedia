-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.stopped_iteration_first_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T13:14:44.721432+00:00
-- url     : https://prove2.me/submissions/a5ca6644-431a-411e-b2f6-a7ffa17b1770

import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FirstStoppingPrefix
private def stopped {α : Type} (F : α → α) (C : α → Bool) (s : α) : α :=
  if C s then s else F s
theorem first_prefix {α : Type} (F : α → α) (C : α → Bool) (s : α) (t : ℕ) :
    let S : α → α := fun z => if C z then z else F z
    ∃ j≤t, S^[t] s = F^[j] s ∧
      (j=t ∨ C (F^[j] s)=true) ∧
      ∀ k<j,C (F^[k] s)=false := by
  change ∃ j≤t, (stopped F C)^[t] s = F^[j] s ∧
    (j=t ∨ C (F^[j] s)=true) ∧ ∀ k<j,C (F^[k] s)=false
  induction t with
  | zero =>
    refine ⟨0,Nat.le_refl _,rfl,Or.inl rfl,?_⟩
    intro k hk
    exact False.elim (Nat.not_lt_zero k hk)
  | succ t ih =>
    obtain ⟨j,hj,hvalue,hterm,hpre⟩ := ih
    by_cases hh : C (F^[j] s)=true
    · refine ⟨j,Nat.le_trans hj (Nat.le_succ t),?_,Or.inr hh,hpre⟩
      calc
        (stopped F C)^[t+1] s = stopped F C ((stopped F C)^[t] s) := by
          rw [Function.iterate_succ_apply']
        _ = stopped F C (F^[j] s) := congrArg (stopped F C) hvalue
        _ = F^[j] s := by simp only [stopped,if_pos hh]
    · have he : j=t := hterm.resolve_right hh
      subst j
      have hc : C (F^[t] s)=false := by
        cases h : C (F^[t] s)
        · rfl
        · exact False.elim (hh h)
      refine ⟨t+1,Nat.le_refl _,?_,Or.inl rfl,?_⟩
      · calc
          (stopped F C)^[t+1] s = stopped F C ((stopped F C)^[t] s) := by
            rw [Function.iterate_succ_apply']
          _ = stopped F C (F^[t] s) := congrArg (stopped F C) hvalue
          _ = F (F^[t] s) := by simp only [stopped,hc,Bool.false_eq_true,↓reduceIte]
          _ = F^[t+1] s := by rw [Function.iterate_succ_apply']
      · intro k hk
        by_cases hkt : k<t
        · exact hpre k hkt
        · have he : k=t := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.le_of_not_gt hkt)
          subst k
          exact hc
end StudentTeacher976.Adaptivity.FirstStoppingPrefix
end

section
open StudentTeacher976.Adaptivity
theorem solution {α : Type} (F : α → α) (C : α → Bool) (s : α) (t : ℕ) :
    let S : α → α := fun z => if C z then z else F z
    ∃ j≤t, S^[t] s = F^[j] s ∧
      (j=t ∨ C (F^[j] s)=true) ∧
      ∀ k<j,C (F^[k] s)=false := FirstStoppingPrefix.first_prefix F C s t
end
