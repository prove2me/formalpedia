-- Prove2me | solution 1 for KeychainProblem.observation_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:11:14.67517+00:00
-- url     : https://prove2.me/submissions/8b7a1dfc-c56c-4e5e-ab6f-cd0b22b1986f

import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

open KeychainProblem

private theorem avg_le {α : Type} [Fintype α] (p : PMF α) (f : α → ℝ) (b : ℝ)
    (hf : ∀ a, f a ≤ b) : ∑ a, (p a).toReal * f a ≤ b := by
  have hp : ∑ a, (p a).toReal = 1 := by
    have ht := p.tsum_coe
    rw [tsum_fintype] at ht
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), ht, ENNReal.toReal_one]
  calc
    _ ≤ ∑ a, (p a).toReal * b := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = b := by rw [← Finset.sum_mul, hp, one_mul]

private theorem run_bounds {n m : ℕ} (π : OPolicy n m) (k : Fin n) (r : ℕ) (h : OHist n m) :
    0 ≤ kosRun π k r h ∧ kosRun π k r h ≤ r := by
  induction r generalizing h with
  | zero => simp [kosRun]
  | succ r ih =>
    rw [kosRun]
    constructor
    · apply Finset.sum_nonneg
      intro a _
      apply mul_nonneg ENNReal.toReal_nonneg
      cases a with
      | none => rfl
      | some p => exact add_nonneg (by split <;> norm_num) (ih _).1
    · apply avg_le
      intro a
      cases a with
      | none => positivity
      | some p =>
        have hb := (ih (h ++ [(p.1,p.2,decide (p.2 = k))])).2
        have hi : (if p.2 = k then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
        change (if p.2 = k then 1 else 0) + _ ≤ (r.succ : ℝ)
        push_cast
        linarith

private theorem sum_bound {n m : ℕ} (π : OPolicy n m) (r : ℕ) (h : OHist n m) :
    ∑ k, kosRun π k r h ≤ (r : ℝ) * (r + 1) / 2 := by
  induction r generalizing h with
  | zero => simp [kosRun]
  | succ r ih =>
    simp only [kosRun]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    apply avg_le
    intro a
    cases a with
    | none => simp; positivity
    | some p =>
      let miss := fun k => kosRun π k r (h ++ [(p.1,p.2,false)])
      have hb : ∑ k, miss k ≤ (r : ℝ) * (r + 1) / 2 := ih _
      calc
        _ ≤ ∑ k, (miss k + if p.2 = k then (r : ℝ) + 1 else 0) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases he : p.2 = k
          · simp only [he, if_true, decide_true]
            have hu := (run_bounds π k r (h ++ [(p.1,k,true)])).2
            have hl : 0 ≤ miss k := (run_bounds π k r _).1
            simp only [he] at *
            linarith
          · simp [he,miss]
        _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          simp
          nlinarith

theorem solution (n : ℕ) (hn : 0 < n) (C : Fin n → Finset (Fin n))
    (_hC : ∀ j, (C j).Nonempty) (π : OPolicy n n) (_hπ : π.Valid C) :
    kosReward (uniformPrior n) π ≤ ((n : ℝ) + 1) / 2 := by
  unfold kosReward uniformPrior
  rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul]
  apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
  linarith [sum_bound π n []]
