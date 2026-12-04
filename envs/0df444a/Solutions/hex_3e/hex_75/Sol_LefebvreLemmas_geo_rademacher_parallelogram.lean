-- Prove2me | solution 1 for LefebvreLemmas.geo_rademacher_parallelogram
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:51:52.555626+00:00
-- url     : https://prove2.me/submissions/921b482f-85e8-45a5-86d4-54dff8379dd4

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (x : Fin n → E) :
    ∑ ε : Fin n → Bool, ‖∑ i, (if ε i then (1 : ℝ) else -1) • x i‖ ^ 2 =
      2 ^ n * ∑ i, ‖x i‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true,
      Bool.false_eq_true, if_false, one_smul, neg_smul]
    have hpar : ∀ S : E, ‖x 0 + S‖ ^ 2 + ‖-x 0 + S‖ ^ 2 = 2 * ‖x 0‖ ^ 2 + 2 * ‖S‖ ^ 2 := by
      intro S
      rw [norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_left]
      ring
    rw [← Finset.sum_add_distrib]
    simp_rw [hpar]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih (fun i => x i.succ)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
