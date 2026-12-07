-- Prove2me | solution 1 for CalendarDependentRM.relaxed_dominates
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:55:01.077564+00:00
-- url     : https://prove2.me/submissions/fda2ae13-533b-40eb-84bf-4bc1239c263e

import Mathlib
import Definitions.hex_bc.hex_86.Def_CalendarDependentRM_Instance_Jtilde

open scoped Classical

namespace CalendarDependentRM

lemma rd_theta_mem {K T : ℕ} (C : DemandChain K T) (k : Fin K) (t : ℕ) (q : Fin T) :
    0 ≤ C.theta k t q ∧ C.theta k t q ≤ 1 := by
  have h0 : ∀ s, 0 ≤ C.tail k q s := fun s =>
    Finset.sum_nonneg fun p _ => C.trans_nonneg k q p
  have hle : C.tail k q (t + 1) ≤ C.tail k q t := by
    unfold DemandChain.tail
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      omega
    · intro p _ _; exact C.trans_nonneg k q p
  unfold DemandChain.theta
  exact ⟨div_nonneg (h0 _) (h0 _), div_le_one_of_le₀ hle (h0 _)⟩

theorem rd_aux {R J : Type*} [Fintype R] [Fintype J] {K T : ℕ} (I : Instance R J K T)
    (μ : Fin K → R → Fin T → Fin T → ℝ) (hμ : ∀ k i t q, 0 ≤ μ k i t q) (k t : ℕ)
    (y : R → ℕ) (q : Fin T) :
    I.valueFn k t y q ≤ I.Jtilde μ k t (fun i => (y i : ℤ)) q := by
  rw [Instance.valueFn, Instance.Jtilde]
  split_ifs with h
  · apply Finset.sup'_le
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ u))
    have hcast : ∀ j, (fun i => ((y i - I.a i j * (u j).toNat : ℕ) : ℤ)) =
        fun i => (y i : ℤ) - (I.a i j : ℤ) * ((u j).toNat : ℤ) := by
      intro j; funext i
      rw [Nat.cast_sub (hu i j)]; push_cast; ring
    obtain ⟨th0, th1⟩ := rd_theta_mem I.chain ⟨k, h.1⟩ t q
    have hrest : 0 ≤ ∑ i, ∑ j, I.lam ⟨k, h.1⟩ ⟨t, h.2⟩ j * μ ⟨k, h.1⟩ i ⟨t, h.2⟩ q *
        (((y i : ℤ) : ℝ) - (I.a i j : ℝ) * ((u j).toNat : ℝ)) := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      apply mul_nonneg (mul_nonneg (I.lam_nonneg _ _ _) (hμ _ _ _ _))
      have := hu i j
      have : ((I.a i j * (u j).toNat : ℕ) : ℝ) ≤ (y i : ℝ) := by exact_mod_cast this
      push_cast at this
      simp only [Int.cast_natCast]; linarith
    refine le_trans ?_ (le_add_of_nonneg_right hrest)
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (I.lam_nonneg _ _ _)
    have e1 := rd_aux I μ hμ k (t + 1) (fun i => y i - I.a i j * (u j).toNat) q
    have e2 := rd_aux I μ hμ (k + 1) 0 (fun i => y i - I.a i j * (u j).toNat) ⟨t, h.2⟩
    rw [hcast j] at e1 e2
    gcongr
  · exact le_rfl
termination_by (K - k, T - t)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

end CalendarDependentRM

theorem solution {R J : Type*} [Fintype R] [Fintype J] {K T : ℕ} (I : CalendarDependentRM.Instance R J K T)
    (μ : Fin K → R → Fin T → Fin T → ℝ) (hμ : ∀ k i t q, 0 ≤ μ k i t q) (k : Fin K) (t : Fin T)
    (y : R → ℕ) (q : Fin T) :
    I.valueFn k t y q ≤ I.Jtilde μ k t (fun i => (y i : ℤ)) q :=
  CalendarDependentRM.rd_aux I μ hμ k t y q
