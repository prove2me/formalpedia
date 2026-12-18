-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:34:59.695699+00:00
-- url     : https://prove2.me/submissions/0bf5960a-2351-4a8e-a8e0-eb4fb1bfd707

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic.L31

open Inst

open Classical in
theorem sum_sigma_ite (N : Inst) (i' i : N.I) (q : N.P i) (ε : ℝ) :
    ∑ p' : N.P i', (if (⟨i', p'⟩ : N.Path) = ⟨i, q⟩ then ε else 0) = if i' = i then ε else 0 := by
  classical
  by_cases hi : i' = i
  · subst hi
    rw [if_pos rfl, Finset.sum_eq_single q]
    · exact if_pos rfl
    · intro b _ hb
      exact if_neg fun h => hb (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · intro h; exact absurd (Finset.mem_univ q) h
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun p' _ => if_neg fun h => hi (Sigma.mk.inj_iff.1 h).1

end CarbonPricingTraffic.L31

open CarbonPricingTraffic CarbonPricingTraffic.L31 in
theorem solution (N : Inst) (c : N.Flow → N.Flow) (x : N.Flow) (hx : x ∈ N.feasible) :
    N.IsWardrop c x ↔ ∀ y ∈ N.feasible, 0 ≤ ∑ ip, c x ip * (y ip - x ip) := by
  classical
  obtain ⟨hx0, hxd⟩ := hx
  constructor
  · rintro ⟨-, hw⟩ y ⟨hy0, hyd⟩
    rw [Fintype.sum_sigma]
    refine Finset.sum_nonneg fun i _ => ?_
    have hne : (Finset.univ : Finset (N.P i)).Nonempty := Finset.univ_nonempty
    set m := Finset.univ.inf' hne (fun p : N.P i => c x ⟨i, p⟩)
    have hm : ∀ p : N.P i, m ≤ c x ⟨i, p⟩ := fun p => Finset.inf'_le _ (Finset.mem_univ p)
    have hxm : ∀ p : N.P i, c x ⟨i, p⟩ * x ⟨i, p⟩ = m * x ⟨i, p⟩ := by
      intro p
      rcases (hx0 ⟨i, p⟩).lt_or_eq with hp | hp
      · congr 1
        exact le_antisymm (Finset.le_inf' _ _ fun q _ => hw i p q hp) (hm p)
      · rw [← hp]; ring
    have h1 : ∑ p : N.P i, c x ⟨i, p⟩ * x ⟨i, p⟩ = m * N.d i := by
      rw [Finset.sum_congr rfl fun p _ => hxm p, ← Finset.mul_sum, hxd]
    have h2 : m * N.d i ≤ ∑ p : N.P i, c x ⟨i, p⟩ * y ⟨i, p⟩ := by
      rw [← hyd i, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hm p) (hy0 _)
    have : ∑ p : N.P i, c x ⟨i, p⟩ * (y ⟨i, p⟩ - x ⟨i, p⟩) =
        ∑ p : N.P i, c x ⟨i, p⟩ * y ⟨i, p⟩ - ∑ p : N.P i, c x ⟨i, p⟩ * x ⟨i, p⟩ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [this]; linarith
  · intro hvi
    refine ⟨⟨hx0, hxd⟩, fun i p q hp => ?_⟩
    by_contra hlt
    push Not at hlt
    have hpq : p ≠ q := by rintro rfl; exact lt_irrefl _ hlt
    set ε := x ⟨i, p⟩ with hε
    let y : N.Flow := fun ip =>
      x ip + (if ip = ⟨i, q⟩ then ε else 0) - (if ip = ⟨i, p⟩ then ε else 0)
    have hy : y ∈ N.feasible := by
      refine ⟨fun ip => ?_, fun i' => ?_⟩
      · simp only [y]
        by_cases h2 : ip = ⟨i, p⟩
        · have h1 : ip ≠ ⟨i, q⟩ := by
            rw [h2]; intro h'; exact hpq (eq_of_heq (Sigma.mk.inj_iff.1 h').2)
          rw [if_neg h1, if_pos h2, h2]; linarith
        · rw [if_neg h2]; have := hx0 ip; split_ifs <;> linarith
      · show ∑ p' : N.P i', (x ⟨i', p'⟩ + (if (⟨i', p'⟩ : N.Path) = ⟨i, q⟩ then ε else 0) -
          (if (⟨i', p'⟩ : N.Path) = ⟨i, p⟩ then ε else 0)) = N.d i'
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hxd i', sum_sigma_ite N i' i q ε,
          sum_sigma_ite N i' i p ε]
        ring
    have hval : ∑ ip, c x ip * (y ip - x ip) = ε * (c x ⟨i, q⟩ - c x ⟨i, p⟩) := by
      have : ∀ ip, c x ip * (y ip - x ip) =
          (if ip = ⟨i, q⟩ then c x ip * ε else 0) - (if ip = ⟨i, p⟩ then c x ip * ε else 0) := by
        intro ip; simp only [y]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun ip _ => this ip, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]; ring
    have := hvi y hy
    rw [hval] at this
    have : 0 < ε * (c x ⟨i, p⟩ - c x ⟨i, q⟩) := mul_pos hp (by linarith)
    linarith
