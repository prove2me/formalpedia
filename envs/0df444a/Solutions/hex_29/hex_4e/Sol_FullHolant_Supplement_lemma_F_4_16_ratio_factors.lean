-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_4_16_ratio_factors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:46.866502+00:00
-- url     : https://prove2.me/submissions/cf464281-454f-4b4a-89cb-3ce73a02bc3a

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp

open Finset

theorem solution {m : ℕ} {Y : Fin m → Type} (g : (j : Fin m) → Y j → ℂ) (c : ℂ)
    (h : ((j : Fin m) → Y j) → ℂ) (hh : ∀ x, h x = c * ∏ j, g j (x j))
    (α : (j : Fin m) → Y j) (hα : h α ≠ 0) :
    (∀ j z, h (Function.update α j z) / h α = g j z / g j (α j)) ∧
    (∀ x, h x = h α * ∏ j, h (Function.update α j (x j)) / h α) := by
  have hc : c ≠ 0 := by intro h0; apply hα; rw [hh, h0, zero_mul]
  have hg : ∀ k, g k (α k) ≠ 0 := by
    intro k h0; apply hα; rw [hh, prod_eq_zero (mem_univ k) h0, mul_zero]
  have hupd : ∀ j z, ∏ k, g k (Function.update α j z k) =
      g j z * ∏ k ∈ univ.erase j, g k (α k) := by
    intro j z
    rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have hR : ∀ j, ∏ k ∈ univ.erase j, g k (α k) ≠ 0 := fun j =>
    prod_ne_zero_iff.mpr (fun k _ => hg k)
  have hα' : ∀ j, ∏ k, g k (α k) = g j (α j) * ∏ k ∈ univ.erase j, g k (α k) := by
    intro j; exact (mul_prod_erase univ (fun k => g k (α k)) (mem_univ j)).symm
  have first : ∀ j z, h (Function.update α j z) / h α = g j z / g j (α j) := by
    intro j z
    rw [hh, hh, hupd, hα' j]
    have := hR j; have := hg j
    field_simp
  refine ⟨first, ?_⟩
  intro x
  simp_rw [first]
  rw [prod_div_distrib, hh, hh α]
  have : ∏ j, g j (α j) ≠ 0 := prod_ne_zero_iff.mpr (fun k _ => hg k)
  field_simp
