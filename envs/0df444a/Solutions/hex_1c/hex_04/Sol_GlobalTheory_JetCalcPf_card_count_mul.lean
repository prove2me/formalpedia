-- Prove2me | solution 1 for GlobalTheory.JetCalcPf.card_count_mul
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T07:35:46.056398+00:00
-- url     : https://prove2.me/submissions/b69cd400-d7cf-4b15-a474-9140c4d938a4

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open scoped Classical

theorem solution {I : Type} [Fintype I] (k : ℕ) (ν : I → ℕ) (hν : ∑ i, ν i = k) :
    (Finset.univ.filter (fun s : Fin k → I => ∀ i, (List.ofFn s).count i = ν i)).card * ∏ i, (ν i).factorial
      = k.factorial := by
  have cons_iff : ∀ (k : ℕ) (ν : I → ℕ) (a : I) (s' : Fin k → I),
      ((∀ i, (List.ofFn (Fin.cons a s' : Fin (k+1) → I)).count i = ν i) ↔
        (1 ≤ ν a ∧ ∀ i, (List.ofFn s').count i = Function.update ν a (ν a - 1) i)) := by
    intro k ν a s'
    have hl : ∀ i, (List.ofFn (Fin.cons a s' : Fin (k+1) → I)).count i
        = (List.ofFn s').count i + (if a = i then 1 else 0) := by
      intro i
      rw [List.ofFn_succ]
      simp [List.count_cons]
    simp only [hl]
    constructor
    · intro h
      have ha := h a
      simp at ha
      refine ⟨by omega, fun i => ?_⟩
      by_cases hi : i = a
      · subst hi; simp; omega
      · have := h i
        simp [Ne.symm hi] at this
        simp [Function.update_of_ne hi, this]
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = a
      · subst hi; have := h2 i; simp at this ⊢; omega
      · have := h2 i
        simp [Function.update_of_ne hi] at this
        simp [Ne.symm hi, this]
  have key : ∀ (k : ℕ) (ν : I → ℕ), ∑ i, ν i = k →
      (∑ s : Fin k → I, if (∀ i, (List.ofFn s).count i = ν i) then 1 else 0) * ∏ i, (ν i).factorial
        = k.factorial := by
    intro k
    induction k with
    | zero =>
      intro ν hν
      have hz : ∀ i, ν i = 0 := fun i => Finset.sum_eq_zero_iff.1 hν i (Finset.mem_univ i)
      simp [hz]
    | succ k ih =>
      intro ν hν
      have e : (∑ s : Fin (k+1) → I, if (∀ i, (List.ofFn s).count i = ν i) then 1 else 0) =
          ∑ a : I, if 1 ≤ ν a then
            ∑ s' : Fin k → I, (if (∀ i, (List.ofFn s').count i = Function.update ν a (ν a - 1) i) then 1 else 0)
          else 0 := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => I)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases h : 1 ≤ ν a
        · rw [if_pos h]
          refine Finset.sum_congr rfl (fun s' _ => ?_)
          have := cons_iff k ν a s'
          have h2 : (Fin.consEquiv fun _ : Fin (k+1) => I) (a, s') = Fin.cons a s' := rfl
          rw [h2]
          simp only [this, h, true_and]
        · rw [if_neg h]
          refine Finset.sum_eq_zero (fun s' _ => ?_)
          have := cons_iff k ν a s'
          have h2 : (Fin.consEquiv fun _ : Fin (k+1) => I) (a, s') = Fin.cons a s' := rfl
          rw [h2, if_neg (fun hP => h (this.1 hP).1)]
      rw [e, Finset.sum_mul]
      have hterm : ∀ a : I, (if 1 ≤ ν a then
            ∑ s' : Fin k → I, (if (∀ i, (List.ofFn s').count i = Function.update ν a (ν a - 1) i) then 1 else 0)
          else 0) * ∏ i, (ν i).factorial = ν a * k.factorial := by
        intro a
        by_cases h : 1 ≤ ν a
        · rw [if_pos h]
          have hsum : ∑ i, Function.update ν a (ν a - 1) i = k := by
            rw [Finset.sum_update_of_mem (Finset.mem_univ a)]
            have : ∑ i, ν i = ν a + ∑ x ∈ Finset.univ \ {a}, ν x := by
              rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            omega
          have h1 := ih _ hsum
          have hp : ∏ i, (ν i).factorial = ν a * ∏ i, (Function.update ν a (ν a - 1) i).factorial := by
            have e1 : ∏ i, (ν i).factorial = (ν a).factorial * ∏ x ∈ Finset.univ.erase a, (ν x).factorial :=
              (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm
            have e2 : ∏ i, (Function.update ν a (ν a - 1) i).factorial
                = (ν a - 1).factorial * ∏ x ∈ Finset.univ.erase a, (ν x).factorial := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
              congr 1
              · simp
              · refine Finset.prod_congr rfl (fun x hx => ?_)
                simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
            rw [e1, e2, ← mul_assoc, Nat.mul_factorial_pred (by omega)]
          rw [hp, ← mul_assoc, mul_comm _ (ν a), mul_assoc, ← h1]
        · rw [if_neg h]
          have : ν a = 0 := by omega
          simp [this]
      rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, hν, Nat.factorial_succ]
  have := key k ν hν
  rw [Finset.card_filter]
  exact this

