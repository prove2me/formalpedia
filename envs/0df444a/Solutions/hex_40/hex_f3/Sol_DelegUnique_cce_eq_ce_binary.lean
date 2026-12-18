-- Prove2me | solution 1 for DelegUnique.cce_eq_ce_binary
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:20:12.82603+00:00
-- url     : https://prove2.me/submissions/e95c5601-112d-4850-94d3-e36fc91c69d0

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE

open DelegUnique Finset

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (hA : ∀ i, Fintype.card (A i) = 2)
    (u : ι → (∀ i, A i) → ℝ) : CCE u = CE u := by
  have key : ∀ (μ : (∀ i, A i) → ℝ) (i : ι) (t : A i),
      expU u μ i - devU u μ i t = ∑ r : A i, ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = r),
        μ a * (u i a - u i (Function.update a i t)) := by
    intro μ i t
    rw [Finset.sum_fiberwise univ (fun a : ∀ j, A j => a i)
      (fun a => μ a * (u i a - u i (Function.update a i t)))]
    simp [expU, devU, mul_sub, Finset.sum_sub_distrib]
  have zero : ∀ (μ : (∀ i, A i) → ℝ) (i : ι) (t : A i),
      ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = t),
        μ a * (u i a - u i (Function.update a i t)) = 0 := by
    intro μ i t
    apply Finset.sum_eq_zero
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [← ha, Function.update_eq_self]
    ring
  ext μ
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun i r t => ?_⟩
    by_cases hrt : r = t
    · subst hrt
      rw [zero]
    · have huniv : (univ : Finset (A i)) = {r, t} := by
        symm
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hrt, hA]
      have hk := key μ i t
      rw [huniv, Finset.sum_pair hrt, zero, add_zero] at hk
      linarith [h i t]
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun i t => ?_⟩
    have hk := key μ i t
    have hn : 0 ≤ ∑ r : A i, ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = r),
        μ a * (u i a - u i (Function.update a i t)) :=
      Finset.sum_nonneg (fun r _ => h i r t)
    linarith
