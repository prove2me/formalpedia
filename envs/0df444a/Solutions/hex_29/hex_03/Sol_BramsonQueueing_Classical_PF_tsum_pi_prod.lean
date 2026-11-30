-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.tsum_pi_prod
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:40.282081+00:00
-- url     : https://prove2.me/submissions/e15787d3-ce32-40a0-809d-d10caa48f18d

import Mathlib

open scoped NNReal ENNReal

namespace PFtp

theorem fin_case : ∀ (n : ℕ) (S : Fin n → Type*) [∀ i, Countable (S i)]
    (f : ∀ i, S i → ℝ≥0∞),
    ∑' x : (∀ i, S i), ∏ i, f i (x i) = ∏ i, ∑' a, f i a
  | 0, S, _, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : Unique (∀ i : Fin 0, S i) := Pi.uniqueOfIsEmpty _
    rw [tsum_fintype]
    simp
  | n + 1, S, _, f => by
    have ih := fin_case n (fun i => S i.succ) (fun i => f i.succ)
    rw [← (Fin.consEquiv S).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun a (b : ∀ i : Fin n, S i.succ) => f 0 a * ∏ x, f x.succ (b x))]
    simp only [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih]

end PFtp

namespace BramsonQueueing.Classical

theorem PFtp_main {J : Type*} [Fintype J] [DecidableEq J] {S : J → Type*}
    [∀ j, Countable (S j)] (f : ∀ j, S j → ℝ≥0∞) :
    ∑' x : (∀ j, S j), ∏ j, f j (x j) = ∏ j, ∑' a, f j a := by
  set e := Fintype.equivFin J
  have h := PFtp.fin_case (Fintype.card J) (fun i => S (e.symm i)) (fun i => f (e.symm i))
  rw [← (Equiv.piCongrLeft' S e).symm.tsum_eq]
  have h1 : ∀ x : (∀ i, S (e.symm i)),
      ∏ j, f j ((Equiv.piCongrLeft' S e).symm x j) = ∏ i, f (e.symm i) (x i) := by
    intro x
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.piCongrLeft'_symm_apply_apply]
  simp only [h1, h]
  exact e.symm.prod_comp (fun j => ∑' a, f j a)

end BramsonQueueing.Classical

open BramsonQueueing.Classical

theorem solution {J : Type*} [Fintype J] [DecidableEq J] {S : J → Type*}
    [∀ j, Countable (S j)] (f : ∀ j, S j → ℝ≥0∞) :
    ∑' x : (∀ j, S j), ∏ j, f j (x j) = ∏ j, ∑' a, f j a :=
  PFtp_main f
