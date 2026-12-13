-- Prove2me | solution 1 for OptLindbladSim.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:54:42.375924+00:00
-- url     : https://prove2.me/submissions/765e1bf8-1ccf-43b5-a444-2e57f4a066b3

import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder
namespace OptLindbladSim
open Polynomial

lemma nonneg_closed_mul (P R : ℝ[X]) (hP : ∀ k, 0 ≤ P.coeff k) (hR : ∀ k, 0 ≤ R.coeff k) :
    ∀ k, 0 ≤ (P * R).coeff k := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP _) (hR _)

lemma nonneg_closed_pow (P : ℝ[X]) (hP : ∀ k, 0 ≤ P.coeff k) (n : ℕ) :
    ∀ k, 0 ≤ (P ^ n).coeff k := by
  induction n with
  | zero => intro k; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact nonneg_closed_mul _ _ ih hP

lemma f_eq (q : ℕ) : FPoly q = C (((1:ℝ)/2)^(2*q)) * (X^(4*q) * (1+X^2)^(2*q)) := by
  unfold FPoly pPoly
  rw [mul_pow, mul_pow, ← pow_mul, ← C_pow]
  rw [show 2 * (2 * q) = 4 * q by ring]

lemma f_nonneg (q k : ℕ) : 0 ≤ (FPoly q).coeff k := by
  rw [f_eq, coeff_C_mul]
  refine mul_nonneg (by positivity) ?_
  rw [coeff_X_pow_mul']
  split_ifs
  · apply nonneg_closed_pow
    intro j
    rw [coeff_add, coeff_one, coeff_X_pow]
    split_ifs <;> norm_num
  · exact le_rfl

lemma f_zero (q k : ℕ) (h : k < 4*q ∨ 8*q < k) : (FPoly q).coeff k = 0 := by
  rw [f_eq, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h1
  · have : ((1+X^2 : ℝ[X])^(2*q)).coeff (k - 4*q) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have h2 : ((1+X^2 : ℝ[X])).natDegree ≤ 2 := by compute_degree
      have := natDegree_pow_le (p := (1+X^2 : ℝ[X])) (n := 2*q)
      have h3 : (2*q) * ((1+X^2 : ℝ[X])).natDegree ≤ (2*q) * 2 := Nat.mul_le_mul_left _ h2
      omega
    rw [this]; simp
  · simp

lemma f_deg (q : ℕ) : (FPoly q).natDegree ≤ 8*q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN; exact f_zero q N (Or.inr hN)

lemma f_S0 (q n : ℕ) (hn : 8*q < n) : ∑ j ∈ Finset.range n, (FPoly q).coeff j = 1 := by
  have h := eval_eq_sum_range' (p := FPoly q) (n := n) (by have := f_deg q; omega) 1
  have h1 : (FPoly q).eval 1 = 1 := by
    simp [FPoly, pPoly]; norm_num
  simpa [h1] using h.symm

lemma f_S1 (q : ℕ) (hq : 1 ≤ q) (n : ℕ) (hn : 8*q < n) : ∑ j ∈ Finset.range n, (j:ℝ) * (FPoly q).coeff j = 6*q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hd : (derivative (FPoly q)).natDegree < m := by
    have := natDegree_derivative_le (FPoly q)
    have := f_deg q
    omega
  have h := eval_eq_sum_range' (p := derivative (FPoly q)) (n := m) hd 1
  have h1 : (derivative (FPoly q)).eval 1 = 6*q := by
    simp [FPoly, pPoly, derivative_pow]
    norm_num
    ring
  rw [Finset.sum_range_succ']
  simp only [coeff_derivative, one_pow, mul_one] at h
  rw [h1] at h
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

noncomputable def hh (q N : ℕ) : ℝ := if 12*q ≤ N then (FPoly q).coeff (N - 12*q) else 0

lemma hh_nonneg (q N : ℕ) : 0 ≤ hh q N := by
  unfold hh; split_ifs
  · exact f_nonneg _ _
  · exact le_rfl

lemma diff (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    eCoef q n - eCoef q (n+1) = ((12*q:ℝ))⁻¹ * (hh q (n+1) - (FPoly q).coeff (n+1)) := by
  have hg : (X - 1 : ℝ[X]) * gPoly (12*q) = C (((12*q : ℕ):ℝ)⁻¹) * (X^(12*q) - 1) := by
    unfold gPoly
    rw [mul_left_comm, mul_comm (X - 1), geom_sum_mul]
  have key : (X - 1 : ℝ[X]) * QPoly q = C (((12*q : ℕ):ℝ)⁻¹) * (FPoly q * (X^(12*q) - 1)) := by
    unfold QPoly
    rw [mul_left_comm, hg]; ring
  have := congrArg (fun p => p.coeff (n+1)) key
  simp only [sub_mul, one_mul, coeff_sub, coeff_X_mul, coeff_C_mul, mul_sub, coeff_mul_X_pow'] at this
  unfold eCoef hh
  push_cast at this ⊢
  rw [this]
  simp only [mul_one, mul_sub]

lemma lam_eq (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (hN : 1 ≤ N) :
    lamCoef q N = (N:ℝ) * ((12*q:ℝ))⁻¹ * (hh q N - (FPoly q).coeff N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N-1, by omega⟩
  unfold lamCoef
  rw [Nat.add_sub_cancel, diff q hq n]
  push_cast; ring

lemma hh_zero (q N : ℕ) (h : 20*q < N) : hh q N = 0 := by
  unfold hh; split_ifs with h1
  · exact f_zero q _ (Or.inr (by omega))
  · rfl

lemma e_tail (q : ℕ) (hq : 1 ≤ q) : ∀ j, eCoef q (20*q + j) = 0 := by
  have h1 : ∀ j, eCoef q (20*q + j) = eCoef q (20*q) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have := diff q hq (20*q + j)
      rw [hh_zero q _ (by omega), f_zero q _ (Or.inr (by omega))] at this
      simp at this
      rw [← add_assoc] at *
      linarith
  have h2 : eCoef q (20*q) = 0 := by
    rw [← h1 ((QPoly q).natDegree + 1)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  intro j; rw [h1, h2]

lemma tele (q n : ℕ) : ∀ m, ∑ N ∈ Finset.Icc 1 m, (if n < N then eCoef q (N-1) - eCoef q N else 0)
    = if n < m then eCoef q n - eCoef q m else 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    by_cases h : n < m
    · simp [h, show n < m + 1 by omega]
    · by_cases h2 : n = m
      · subst h2; simp
      · simp [h, show ¬ n < m + 1 by omega]

lemma sum_Icc_eq (F : ℕ → ℝ) (M : ℕ) (h0 : F 0 = 0) :
    ∑ N ∈ Finset.Icc 1 M, F N = ∑ N ∈ Finset.range (M+1), F N := by
  have : Finset.range (M+1) = insert 0 (Finset.Icc 1 M) := by
    ext x; simp; omega
  rw [this, Finset.sum_insert (by simp), h0, zero_add]

lemma sumA (q : ℕ) (hq : 1 ≤ q) :
    ∑ N ∈ Finset.range (20*q+1), (N:ℝ) * hh q N = 18*q := by
  have e : 20*q+1 = 12*q + (8*q+1) := by ring
  rw [e, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range (12*q), (x:ℝ) * hh q x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    unfold hh
    rw [if_neg (by simp at hx; omega)]; simp
  rw [h0, zero_add]
  have : ∀ x ∈ Finset.range (8*q+1), ((12*q + x : ℕ):ℝ) * hh q (12*q+x)
      = 12*q * (FPoly q).coeff x + (x:ℝ) * (FPoly q).coeff x := by
    intro x _
    unfold hh
    rw [if_pos (by omega), Nat.add_sub_cancel_left]; push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum,
    f_S0 q _ (by omega), f_S1 q hq _ (by omega)]
  ring

lemma sumB (q : ℕ) (hq : 1 ≤ q) :
    ∑ N ∈ Finset.range (20*q+1), (N:ℝ) * (FPoly q).coeff N = 6*q :=
  f_S1 q hq _ (by omega)

theorem main (q : ℕ) (hq : 1 ≤ q) :
    QPoly q = ∑ N ∈ Finset.Icc 1 (20 * q), Polynomial.C (lamCoef q N) * gPoly N ∧
    (∀ N : ℕ, 20 * q < N → lamCoef q N = 0) ∧
    ∑ N ∈ Finset.Icc 1 (20 * q), lamCoef q N = 1 ∧
    ∑ N ∈ Finset.Icc 1 (20 * q), |lamCoef q N| = 2 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hc : (12*q:ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext n
    rw [finset_sum_coeff]
    have : ∀ N ∈ Finset.Icc 1 (20*q), (C (lamCoef q N) * gPoly N).coeff n
        = if n < N then eCoef q (N-1) - eCoef q N else 0 := by
      intro N hN
      have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N-1, by omega⟩
      rw [coeff_C_mul, gPoly, coeff_C_mul, finset_sum_coeff]
      simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      rw [lamCoef, Nat.add_sub_cancel]
      split_ifs with h
      · push_cast
        field_simp
      · simp
    rw [Finset.sum_congr rfl this, tele]
    have := e_tail q hq
    by_cases h : n < 20*q
    · rw [if_pos h]
      have := this 0; simp at this
      rw [this]; simp [eCoef]
    · rw [if_neg h]
      obtain ⟨j, hj⟩ : ∃ j, n = 20*q + j := ⟨n - 20*q, by omega⟩
      rw [hj]; exact e_tail q hq j
  · intro N hN
    rw [lam_eq q hq N (by omega), hh_zero q N hN, f_zero q N (Or.inr (by omega))]; simp
  · have : ∀ N ∈ Finset.Icc 1 (20*q), lamCoef q N = (12*q:ℝ)⁻¹ * ((N:ℝ) * hh q N - (N:ℝ) * (FPoly q).coeff N) := by
      intro N hN
      rw [lam_eq q hq N (Finset.mem_Icc.mp hN).1]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_Icc_eq (fun N => (N:ℝ) * hh q N) _ (by simp),
      sum_Icc_eq (fun N => (N:ℝ) * (FPoly q).coeff N) _ (by simp), sumA q hq, sumB q hq]
    field_simp; ring
  · have : ∀ N ∈ Finset.Icc 1 (20*q), |lamCoef q N| = (12*q:ℝ)⁻¹ * ((N:ℝ) * hh q N + (N:ℝ) * (FPoly q).coeff N) := by
      intro N hN
      rw [lam_eq q hq N (Finset.mem_Icc.mp hN).1]
      have h1 := hh_nonneg q N
      have h2 := f_nonneg q N
      have h3 : hh q N = 0 ∨ (FPoly q).coeff N = 0 := by
        by_cases h : (FPoly q).coeff N = 0
        · right; exact h
        · left
          have : 4*q ≤ N ∧ N ≤ 8*q := by
            by_contra hc'
            exact h (f_zero q N (by omega))
          unfold hh
          rw [if_neg (by omega)]
      have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
      have hc0 : (0:ℝ) ≤ (12*q:ℝ)⁻¹ := by positivity
      rcases h3 with h3 | h3
      · rw [h3]
        rw [show (N:ℝ) * (12*q:ℝ)⁻¹ * (0 - (FPoly q).coeff N) = -((N:ℝ) * (12*q:ℝ)⁻¹ * (FPoly q).coeff N) by ring,
          abs_neg, abs_of_nonneg (by positivity)]; ring
      · rw [h3]
        rw [abs_of_nonneg (by positivity)]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_Icc_eq (fun N => (N:ℝ) * hh q N) _ (by simp),
      sum_Icc_eq (fun N => (N:ℝ) * (FPoly q).coeff N) _ (by simp), sumA q hq, sumB q hq]
    field_simp; ring

end OptLindbladSim

theorem solution (q : ℕ) (hq : 1 ≤ q) :
    OptLindbladSim.QPoly q = ∑ N ∈ Finset.Icc 1 (20 * q), Polynomial.C (OptLindbladSim.lamCoef q N) * OptLindbladSim.gPoly N ∧
    (∀ N : ℕ, 20 * q < N → OptLindbladSim.lamCoef q N = 0) ∧
    ∑ N ∈ Finset.Icc 1 (20 * q), OptLindbladSim.lamCoef q N = 1 ∧
    ∑ N ∈ Finset.Icc 1 (20 * q), |OptLindbladSim.lamCoef q N| = 2 :=
  OptLindbladSim.main q hq
