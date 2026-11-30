-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.uncertainty_sets_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:16.648799+00:00
-- url     : https://prove2.me/submissions/a3b73f37-bdce-4b48-8123-e1e27f82d9cc

import Mathlib

namespace RDPUSC

lemma pos_comb {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h] at hab ⊢; rw [show b = 1 by linarith]; simpa using hy
  · have := mul_pos h hx; have := mul_nonneg hb hy.le; linarith

lemma neglog_convex {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    -Real.log (a * x + b * y) ≤ a * (-Real.log x) + b * (-Real.log y) := by
  have := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) ha hb hab
  simp only [smul_eq_mul] at this
  linarith

/-- Sublevel sets of `C + ∑ c_j (-log p_j)` (with `c ≥ 0`) inside the open simplex are convex. -/
lemma neglog_set_convex {n : ℕ} (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (C ρ : ℝ) :
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      C + ∑ j, c j * (-Real.log (p j)) ≤ ρ} := by
  intro p ⟨hp, hpp, hpρ⟩ p' ⟨hp', hpp', hpρ'⟩ a b ha hb hab
  refine ⟨(convex_stdSimplex ℝ (Fin n)) hp hp' ha hb hab, fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact pos_comb (hpp j) (hpp' j) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ j, c j * (-Real.log (a * p j + b * p' j)) ≤
        a * ∑ j, c j * (-Real.log (p j)) + b * ∑ j, c j * (-Real.log (p' j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (neglog_convex (hpp j) (hpp' j) ha hb hab) (hc j)
      linarith
    have h2 : C = a * C + b * C := by rw [← add_mul, hab, one_mul]
    have h3 : ρ = a * ρ + b * ρ := by rw [← add_mul, hab, one_mul]
    have hA := mul_le_mul_of_nonneg_left hpρ ha
    have hB := mul_le_mul_of_nonneg_left hpρ' hb
    rw [mul_add] at hA hB
    linarith

end RDPUSC

open RDPUSC in
theorem solution {n : ℕ} (q : Fin n → ℝ) (hqpos : ∀ j, 0 < q j) (ρ K : ℝ)
    (hK : 0 < K) (α : Fin n → ℝ) (hα : ∀ j, 1 ≤ α j) :
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, p j * Real.log (p j / q j) ≤ ρ} ∧
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) ≤ ρ} ∧
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) - Real.log (K * ∏ j, p j ^ (α j - 1)) ≤ ρ} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p ⟨hp, hpρ⟩ p' ⟨hp', hpρ'⟩ a b ha hb hab
    refine ⟨(convex_stdSimplex ℝ (Fin n)) hp hp' ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have split : ∀ x : ℝ, 0 ≤ x → ∀ j, x * Real.log (x / q j) = x * Real.log x - x * Real.log (q j) := by
      intro x hx j
      rcases eq_or_lt_of_le hx with h | h
      · rw [← h]; simp
      · rw [Real.log_div h.ne' (hqpos j).ne']; ring
    have hcv := Real.convexOn_mul_log
    have key : ∀ j, (a * p j + b * p' j) * Real.log ((a * p j + b * p' j) / q j) ≤
        a * (p j * Real.log (p j / q j)) + b * (p' j * Real.log (p' j / q j)) := by
      intro j
      have h0 : 0 ≤ a * p j + b * p' j :=
        add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hp'.1 j))
      rw [split _ h0, split _ (hp.1 j), split _ (hp'.1 j)]
      have := hcv.2 (Set.mem_Ici.mpr (hp.1 j)) (Set.mem_Ici.mpr (hp'.1 j)) ha hb hab
      simp only [smul_eq_mul] at this
      have e : (a * p j + b * p' j) * Real.log (q j) =
          a * (p j * Real.log (q j)) + b * (p' j * Real.log (q j)) := by ring
      linarith
    calc ∑ j, (a * p j + b * p' j) * Real.log ((a * p j + b * p' j) / q j)
        ≤ ∑ j, (a * (p j * Real.log (p j / q j)) + b * (p' j * Real.log (p' j / q j))) :=
          Finset.sum_le_sum fun j _ => key j
      _ = a * ∑ j, p j * Real.log (p j / q j) + b * ∑ j, p' j * Real.log (p' j / q j) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * ρ + b * ρ := add_le_add (mul_le_mul_of_nonneg_left hpρ ha)
          (mul_le_mul_of_nonneg_left hpρ' hb)
      _ = ρ := by rw [← add_mul, hab, one_mul]
  · have e : {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, q j * Real.log (q j / p j) ≤ ρ} =
        {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        (∑ j, q j * Real.log (q j)) + ∑ j, q j * (-Real.log (p j)) ≤ ρ} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        have : ∑ j, q j * Real.log (q j / p j) =
            (∑ j, q j * Real.log (q j)) + ∑ j, q j * (-Real.log (p j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.log_div (hqpos j).ne' (h2 j).ne']; ring
        linarith
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        have : ∑ j, q j * Real.log (q j / p j) =
            (∑ j, q j * Real.log (q j)) + ∑ j, q j * (-Real.log (p j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.log_div (hqpos j).ne' (h2 j).ne']; ring
        linarith
    rw [e]
    exact neglog_set_convex q (fun j => (hqpos j).le) _ ρ
  · have hval : ∀ p : Fin n → ℝ, (∀ j, 0 < p j) →
        ∑ j, q j * Real.log (q j / p j) - Real.log (K * ∏ j, p j ^ (α j - 1)) =
        ((∑ j, q j * Real.log (q j)) - Real.log K) +
          ∑ j, (q j + (α j - 1)) * (-Real.log (p j)) := by
      intro p hp
      rw [Real.log_mul hK.ne' (Finset.prod_ne_zero_iff.mpr fun j _ =>
          (Real.rpow_pos_of_pos (hp j) _).ne'),
        Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hp j) _).ne')]
      have : ∀ j, Real.log (p j ^ (α j - 1)) = (α j - 1) * Real.log (p j) := fun j =>
        Real.log_rpow (hp j) _
      simp only [this]
      have : ∑ j, q j * Real.log (q j / p j) =
          (∑ j, q j * Real.log (q j)) + ∑ j, q j * (-Real.log (p j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.log_div (hqpos j).ne' (hp j).ne']; ring
      rw [this]
      have : ∑ j, (q j + (α j - 1)) * (-Real.log (p j)) =
          ∑ j, q j * (-Real.log (p j)) - ∑ j, (α j - 1) * Real.log (p j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    have e : {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, q j * Real.log (q j / p j) - Real.log (K * ∏ j, p j ^ (α j - 1)) ≤ ρ} =
        {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ((∑ j, q j * Real.log (q j)) - Real.log K) +
          ∑ j, (q j + (α j - 1)) * (-Real.log (p j)) ≤ ρ} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [← hval p h2]⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [hval p h2]⟩
    rw [e]
    exact neglog_set_convex _ (fun j => by have := hqpos j; have := hα j; linarith) _ ρ
