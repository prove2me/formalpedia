-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.coeff_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:49:06.024704+00:00
-- url     : https://prove2.me/submissions/c09602ff-cd32-4cec-a540-dbc2ff2e7d9e

import Mathlib
open Polynomial Finset
namespace BPAcoeff
noncomputable def N (D : ℕ) (P : ℝ[X]) : ℝ := ∑ j ∈ range D, |P.coeff j|
lemma N_nonneg (D : ℕ) (P : ℝ[X]) : 0 ≤ N D P := sum_nonneg fun _ _ => abs_nonneg _
lemma N_add (D : ℕ) (P Q : ℝ[X]) : N D (P + Q) ≤ N D P + N D Q := by
  unfold N; rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [coeff_add]; exact abs_add_le _ _
lemma N_sub (D : ℕ) (P Q : ℝ[X]) : N D (P - Q) ≤ N D P + N D Q := by
  unfold N; rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [coeff_sub]; exact abs_sub _ _
lemma N_C_mul (D : ℕ) (a : ℝ) (P : ℝ[X]) : N D (C a * P) = |a| * N D P := by
  unfold N; rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [coeff_C_mul, abs_mul]
lemma N_mul_X (D : ℕ) (P : ℝ[X]) : N D (P * X) ≤ N D P := by
  cases D with
  | zero => simp [N]
  | succ D =>
    unfold N
    rw [sum_range_succ', coeff_mul_X_zero, abs_zero, add_zero]
    calc ∑ j ∈ range D, |(P * X).coeff (j + 1)| = ∑ j ∈ range D, |P.coeff j| := by
          simp [coeff_mul_X]
      _ ≤ ∑ j ∈ range (D + 1), |P.coeff j| := by
          rw [sum_range_succ]; linarith [abs_nonneg (P.coeff D)]
lemma N_mul_lin (D : ℕ) (P : ℝ[X]) (y : ℝ) : N D (P * (X - C y)) ≤ (1 + |y|) * N D P := by
  have : P * (X - C y) = P * X - C y * P := by ring
  rw [this]
  calc N D (P * X - C y * P) ≤ N D (P * X) + N D (C y * P) := N_sub _ _ _
    _ ≤ N D P + |y| * N D P := by rw [N_C_mul]; linarith [N_mul_X D P]
    _ = (1 + |y|) * N D P := by ring
lemma N_one (D : ℕ) (hD : 1 ≤ D) : N D 1 = 1 := by
  unfold N
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rw [sum_range_succ']
  simp [coeff_one]
lemma N_prod (D : ℕ) (hD : 1 ≤ D) {ι : Type*} [DecidableEq ι] (t : Finset ι) (y : ι → ℝ) :
    N D (∏ j ∈ t, (X - C (y j))) ≤ ∏ j ∈ t, (1 + |y j|) := by
  induction t using Finset.induction_on with
  | empty => simp [N_one D hD]
  | insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_comm (X - C (y a))]
    calc N D ((∏ j ∈ t, (X - C (y j))) * (X - C (y a)))
        ≤ (1 + |y a|) * N D (∏ j ∈ t, (X - C (y j))) := N_mul_lin _ _ _
      _ ≤ (1 + |y a|) * ∏ j ∈ t, (1 + |y j|) := by
          gcongr
lemma N_sum {ι : Type*} (D : ℕ) (t : Finset ι) (f : ι → ℝ[X]) :
    N D (∑ i ∈ t, f i) ≤ ∑ i ∈ t, N D (f i) := by
  unfold N; rw [sum_comm]
  exact sum_le_sum fun j _ => by rw [finsetSum_coeff]; exact abs_sum_le_sum_abs _ _
lemma prod_abs_diff (i : ℕ) : ∀ k, i ≤ k →
    ∏ j ∈ (range (k + 1)).erase i, |(i : ℝ) - j| = (i.factorial : ℝ) * ((k - i).factorial : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert notMem_range_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    rw [← prod_range_reflect]
    have : ∀ j ∈ range i, |(i : ℝ) - ((i - 1 - j : ℕ) : ℝ)| = ((j + 1 : ℕ) : ℝ) := by
      intro j hj
      have hj' := mem_range.mp hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      rw [abs_of_nonneg (by linarith)]; ring
    rw [prod_congr rfl this, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
  | succ k hk ih =>
    rw [range_add_one (n := k + 1), erase_insert_of_ne (by omega), prod_insert (by simp), ih,
      show k + 1 - i = (k - i) + 1 by omega, Nat.factorial_succ]
    push_cast
    have hik : (i : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith : (i : ℝ) - ((k : ℝ) + 1) ≤ 0)]
    rw [Nat.cast_sub hk]; ring
lemma prod_shift (k i : ℕ) (hk : 1 ≤ k) (hi : i ≤ k) :
    (∏ j ∈ (range (k + 1)).erase i, ((k : ℝ) + j)) * (k.factorial : ℝ) ≤
      ((2 * k).factorial : ℝ) := by
  have hmem : i ∈ range (k + 1) := mem_range.mpr (by omega)
  have h1 := mul_prod_erase (range (k + 1)) (fun j : ℕ => ((k : ℝ) + j)) hmem
  have h2 : ∏ j ∈ range (k + 1), ((k : ℝ) + j) = ((k.ascFactorial (k + 1) : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  have h3 := Nat.factorial_mul_ascFactorial' k (k + 1) (by omega)
  rw [show k + (k + 1) - 1 = 2 * k by omega] at h3
  have h3' : ((k - 1).factorial : ℝ) * (k.ascFactorial (k + 1) : ℝ) = ((2 * k).factorial : ℝ) := by
    exact_mod_cast h3
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have := Nat.mul_factorial_pred (n := k) (by omega)
    exact_mod_cast this.symm
  set P := ∏ j ∈ (range (k + 1)).erase i, ((k : ℝ) + j)
  have hP : 0 ≤ P := prod_nonneg fun j _ => by positivity
  rw [← h3', ← h2, ← h1, hkf]
  have : (k : ℝ) ≤ (k : ℝ) + i := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hf : (0:ℝ) ≤ ((k - 1).factorial : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hP hf)]
lemma term_le (k i : ℕ) (hk : 1 ≤ k) (hi : i ≤ k) :
    (∏ j ∈ (range (k + 1)).erase i, ((k : ℝ) + j)) / ∏ j ∈ (range (k + 1)).erase i, |(i : ℝ) - j|
      ≤ ((2 * k).choose k : ℝ) * (k.choose i : ℝ) := by
  rw [prod_abs_diff i k hi]
  have hc1 : ((2 * k).choose k : ℝ) = ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) * (k.factorial : ℝ)) := by
    rw [Nat.cast_choose ℝ (by omega : k ≤ 2 * k), show 2 * k - k = k by omega]
  have hc2 : (k.choose i : ℝ) = (k.factorial : ℝ) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) :=
    Nat.cast_choose ℝ hi
  rw [hc1, hc2]
  have hkpos : (0 : ℝ) < k.factorial := by positivity
  have hipos : (0 : ℝ) < (i.factorial : ℝ) * ((k - i).factorial : ℝ) := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ hipos (by positivity)]
  have := prod_shift k i hk hi
  calc (∏ j ∈ (range (k + 1)).erase i, ((k : ℝ) + j)) * (k.factorial * k.factorial * (i.factorial * (k - i).factorial))
      = ((∏ j ∈ (range (k + 1)).erase i, ((k : ℝ) + j)) * k.factorial) * (k.factorial * (i.factorial * (k - i).factorial)) := by ring
    _ ≤ ((2 * k).factorial : ℝ) * (k.factorial * (i.factorial * (k - i).factorial)) := by gcongr
    _ = (2 * k).factorial * k.factorial * (i.factorial * (k - i).factorial) := by ring
end BPAcoeff
open BPAcoeff in
theorem coeff_sum_le_aux (k : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ k) (B : ℝ)
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q.eval x| ≤ B) :
    ∑ j ∈ Finset.range (k + 1), |Q.coeff j| ≤ (8 : ℝ) ^ k * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul]
    rw [Polynomial.eq_C_of_natDegree_le_zero hQ] at hB ⊢
    simpa using hB 0 ⟨le_rfl, zero_le_one⟩
  set s := range (k + 1)
  set v : ℕ → ℝ := fun i => (i : ℝ) / k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hinj : Set.InjOn v s := by
    intro a _ b _ h
    simp only [v] at h
    have := (div_left_inj' hkR.ne').mp h
    exact_mod_cast this
  have hdeg : Q.degree < #s := by
    rw [card_range]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hQ) (by exact_mod_cast Nat.lt_succ_self k)
  have hQeq := Lagrange.eq_interpolate hinj hdeg
  show N (k + 1) Q ≤ _
  rw [hQeq, Lagrange.interpolate_apply]
  refine le_trans (N_sum _ _ _) ?_
  have hterm : ∀ i ∈ s, N (k + 1) (C (Q.eval (v i)) * Lagrange.basis s v i) ≤
      B * (((2 * k).choose k : ℝ) * (k.choose i : ℝ)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [N_C_mul]
    have hbasis : Lagrange.basis s v i =
        C (∏ j ∈ s.erase i, (v i - v j)⁻¹) * ∏ j ∈ s.erase i, (X - C (v j)) := by
      unfold Lagrange.basis Lagrange.basisDivisor
      rw [prod_mul_distrib, map_prod]
    have hNb : N (k + 1) (Lagrange.basis s v i) ≤
        (∏ j ∈ (range (k + 1)).erase i, ((k : ℝ) + j)) /
          ∏ j ∈ (range (k + 1)).erase i, |(i : ℝ) - j| := by
      rw [hbasis, N_C_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (N_prod _ (by omega) _ _) (abs_nonneg _)) ?_
      rw [abs_prod, ← prod_div_distrib, ← prod_mul_distrib]
      apply le_of_eq
      refine prod_congr rfl fun j hj => ?_
      simp only [v]
      have hji : j ≠ i := (mem_erase.mp hj).1
      have hne : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji.symm)
      rw [abs_inv, show (i : ℝ) / k - j / k = ((i : ℝ) - j) / k by ring, abs_div,
        abs_of_pos hkR, abs_of_nonneg (by positivity : (0:ℝ) ≤ j / k)]
      field_simp
    have hev : |Q.eval (v i)| ≤ B := hB _ ⟨by positivity, by
      simp only [v]; rw [div_le_one hkR]; exact_mod_cast hik⟩
    calc |Q.eval (v i)| * N (k + 1) (Lagrange.basis s v i)
        ≤ B * ((∏ j ∈ (range (k + 1)).erase i, ((k : ℝ) + j)) /
          ∏ j ∈ (range (k + 1)).erase i, |(i : ℝ) - j|) :=
          mul_le_mul hev hNb (N_nonneg _ _) hB0
      _ ≤ B * (((2 * k).choose k : ℝ) * (k.choose i : ℝ)) :=
          mul_le_mul_of_nonneg_left (term_le k i hk hik) hB0
  refine le_trans (sum_le_sum hterm) ?_
  rw [← mul_sum, ← mul_sum]
  have hsum : ∑ i ∈ s, (k.choose i : ℝ) = 2 ^ k := by
    have := Nat.sum_range_choose k
    exact_mod_cast this
  rw [hsum]
  have hc : ((2 * k).choose k : ℝ) ≤ 4 ^ k := by
    have := Nat.centralBinom_le_four_pow k
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have : ((2 * k).choose k : ℝ) * 2 ^ k ≤ 8 ^ k := by
    calc ((2 * k).choose k : ℝ) * 2 ^ k ≤ 4 ^ k * 2 ^ k := by gcongr
      _ = 8 ^ k := by rw [← mul_pow]; norm_num
  nlinarith
theorem solution (k : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ k) (B : ℝ)
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q.eval x| ≤ B) :
    ∑ j ∈ Finset.range (k + 1), |Q.coeff j| ≤ (8 : ℝ) ^ k * B :=
  coeff_sum_le_aux k Q hQ B hB
