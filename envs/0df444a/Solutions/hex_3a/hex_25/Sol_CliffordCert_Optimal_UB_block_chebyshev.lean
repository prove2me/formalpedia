-- Prove2me | solution 1 for CliffordCert.Optimal.UB.block_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:32.862672+00:00
-- url     : https://prove2.me/submissions/df9fab18-07b0-4dc2-ac4c-90b914bd36e3

import Mathlib
set_option autoImplicit false
noncomputable section
open scoped BigOperators
theorem solution {Ω : Type} [Fintype Ω] {L : ℕ} (hL : 0 < L)
    (p x : Fin L → Ω → ℝ) (hp : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (a : ℝ) (ha : 0 < a) :
    ∑ z : Fin L → Ω, (if a ≤ |(∑ i, x i (z i)) / L - (∑ i, ∑ ω, p i ω * x i ω) / L| then
        ∏ i, p i (z i) else 0) ≤
      (∑ i, ∑ ω, p i ω * (x i ω - ∑ ω', p i ω' * x i ω') ^ 2) / ((L : ℝ) ^ 2 * a ^ 2) := by
  classical
  set μ : Fin L → ℝ := fun i => ∑ ω', p i ω' * x i ω' with hμ
  set c : Fin L → Ω → ℝ := fun i ω => x i ω - μ i with hc
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hprod : ∀ h : Fin L → Ω → ℝ, ∑ z : Fin L → Ω, ∏ i, h i (z i) = ∏ i, ∑ ω, h i ω := by
    intro h; exact (Fintype.prod_sum h).symm
  have hpz : ∀ z : Fin L → Ω, 0 ≤ ∏ i, p i (z i) := fun z =>
    Finset.prod_nonneg fun i _ => hp i (z i)
  have hmean0 : ∀ i, ∑ ω, p i ω * c i ω = 0 := by
    intro i
    simp only [hc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, hμ]; ring
  have hpair : ∀ i k : Fin L, ∑ z : Fin L → Ω, c i (z i) * c k (z k) * ∏ j, p j (z j) =
      if i = k then ∑ ω, p i ω * (c i ω) ^ 2 else 0 := by
    intro i k
    set h : Fin L → Ω → ℝ := fun j ω =>
      p j ω * ((if j = i then c j ω else 1) * (if j = k then c j ω else 1)) with hh
    have hz : ∀ z : Fin L → Ω, c i (z i) * c k (z k) * ∏ j, p j (z j) = ∏ j, h j (z j) := by
      intro z
      simp only [hh, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      ring
    simp only [hz]
    rw [hprod]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl, Fintype.prod_eq_mul_prod_compl i]
      rw [Finset.prod_eq_one (fun j hj => by
        have : j ≠ i := by simpa using hj
        simp only [hh, if_neg this, mul_one]; exact hp1 j)]
      simp only [hh, if_true, mul_one]
      apply Finset.sum_congr rfl; intro ω _; ring
    · rw [if_neg hik]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [hh, if_true, if_neg hik, mul_one]
      exact hmean0 i
  have hind : ∀ z : Fin L → Ω,
      (if a ≤ |(∑ i, x i (z i)) / L - (∑ i, ∑ ω, p i ω * x i ω) / L| then
        ∏ i, p i (z i) else 0) ≤
        ((∑ i, c i (z i)) ^ 2 / ((L : ℝ) ^ 2 * a ^ 2)) * ∏ i, p i (z i) := by
    intro z
    have hdiff : (∑ i, x i (z i)) / L - (∑ i, ∑ ω, p i ω * x i ω) / L =
        (∑ i, c i (z i)) / L := by
      simp only [hc, hμ, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    split_ifs with h
    · have h1 : a ^ 2 ≤ ((∑ i, c i (z i)) / L) ^ 2 := by
        have hn := neg_abs_le ((∑ i, c i (z i)) / L)
        have := sq_le_sq' (by linarith) h
        rw [sq_abs] at this; exact this
      have h2 : 1 ≤ (∑ i, c i (z i)) ^ 2 / ((L : ℝ) ^ 2 * a ^ 2) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        rw [div_pow, le_div_iff₀ (by positivity)] at h1; linarith
      nlinarith [hpz z]
    · exact mul_nonneg (by positivity) (hpz z)
  calc _ ≤ ∑ z : Fin L → Ω, ((∑ i, c i (z i)) ^ 2 / ((L : ℝ) ^ 2 * a ^ 2)) * ∏ i, p i (z i) :=
        Finset.sum_le_sum fun z _ => hind z
    _ = (∑ i, ∑ k, ∑ z : Fin L → Ω, c i (z i) * c k (z k) * ∏ j, p j (z j)) /
          ((L : ℝ) ^ 2 * a ^ 2) := by
        have : ∀ z : Fin L → Ω, ((∑ i, c i (z i)) ^ 2 / ((L : ℝ) ^ 2 * a ^ 2)) *
            ∏ i, p i (z i) = (∑ i, ∑ k, c i (z i) * c k (z k) * ∏ j, p j (z j)) /
              ((L : ℝ) ^ 2 * a ^ 2) := by
          intro z
          rw [sq, Finset.sum_mul_sum, div_mul_eq_mul_div]
          congr 1
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_mul]
        simp only [this, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
    _ = _ := by
        congr 1
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => hpair i k))]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rfl
