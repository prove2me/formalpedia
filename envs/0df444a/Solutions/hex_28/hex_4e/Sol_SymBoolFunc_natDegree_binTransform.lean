-- Prove2me | solution 1 for SymBoolFunc.natDegree_binTransform
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:45.953854+00:00
-- url     : https://prove2.me/submissions/d862339d-d130-4310-8a95-f6207a200fdf

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform

section

namespace SymBoolFunc

open Polynomial Finset

theorem choose_mul_descFactorial {n i k : ℕ} (hik : i ≤ k) :
    n.choose k * k.descFactorial i = n.descFactorial i * (n - i).choose (k - i) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = i.factorial * (n.choose k * k.choose i) := by ring
    _ = _ := by rw [Nat.choose_mul hik]; ring

/-- The exact falling-factorial binomial identity, including zero endpoints. -/
theorem binomial_descFactorial_sum {R : Type*} [CommRing R] {n i : ℕ} (hi : i ≤ n)
    (x y : R) :
    (∑ k ∈ range (n + 1), (n.choose k : R) * (k.descFactorial i : R) * x ^ k * y ^ (n - k)) =
      (n.descFactorial i : R) * x ^ i * (x + y) ^ (n - i) := by
  rw [show n + 1 = i + (n - i + 1) by omega, sum_range_add]
  have hzero : (∑ k ∈ range i,
      (n.choose k : R) * (k.descFactorial i : R) * x ^ k * y ^ (n - k)) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hk)]
    simp
  rw [hzero, zero_add, add_pow, mul_sum]
  apply sum_congr rfl
  intro j _
  have hc : (n.choose (i + j) : R) * ((i + j).descFactorial i : R) =
      (n.descFactorial i : R) * ((n - i).choose j : R) := by
    have hcN : n.choose (i + j) * (i + j).descFactorial i =
        n.descFactorial i * (n - i).choose j := by
      simpa using choose_mul_descFactorial (n := n) (i := i) (k := i + j) (by omega)
    simpa only [Nat.cast_mul] using congrArg (fun m : ℕ ↦ (m : R)) hcN
  rw [hc, pow_add, show n - (i + j) = n - i - j by omega]
  ring

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- The polynomial `ψ` associated with the ordinary coefficients of `Ψ`. -/
noncomputable def fallingFactorialTest (n : ℕ) {r : ℕ} (a : Fin r → K) : K[X] :=
  ∑ i : Fin r, C (a i / (n.descFactorial i.val : K)) * descPochhammer K i.val

/-- Every polynomial test below degree `r` has the normalized coordinates in the manuscript. -/
theorem exists_fallingFactorialTest {n r : ℕ} (hr : r ≤ n + 1) (ψ : K[X])
    (hψ : ψ.degree < r) : ∃ a : Fin r → K, ψ = fallingFactorialTest n a := by
  classical
  let S : Polynomial.Sequence K :=
    { elems' := descPochhammer K
      degree_eq' := fun i ↦ by
        rw [degree_eq_natDegree (monic_descPochhammer K i).ne_zero, descPochhammer_natDegree] }
  have hspan := S.span_degreeLT (m := r)
    (fun i _ ↦ by change IsUnit (descPochhammer K i).leadingCoeff
                  rw [(monic_descPochhammer K i).leadingCoeff]; exact isUnit_one)
  have hrange : S '' Set.Iio r = Set.range (fun i : Fin r ↦ descPochhammer K i.val) := by
    ext P
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
  rw [hrange] at hspan
  have hm : ψ ∈ Submodule.span K (Set.range (fun i : Fin r ↦ descPochhammer K i.val)) := by
    rw [hspan, mem_degreeLT]
    exact hψ
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  refine ⟨fun i ↦ b i * (n.descFactorial i.val : K), ?_⟩
  rw [fallingFactorialTest]
  have hnz (i : Fin r) : (n.descFactorial i.val : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
  simp only [mul_div_cancel_right₀ _ (hnz _), ← smul_eq_C_mul]
  exact hb.symm

end Field

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

/-- `p = (n - x)/(2n)` as a polynomial in `x`. -/
noncomputable def binP (n : ℕ) : ℂ[X] := C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)

theorem one_sub_binP {n : ℕ} (hn : 0 < n) :
    1 - binP n = C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : (1 : ℂ[X]) = C (1 / (2 * n : ℂ)) * (2 * C (n : ℂ)) := by
    rw [← C_ofNat, ← C_mul, ← C_mul, show (1 / (2 * n : ℂ)) * (2 * n) = 1 by field_simp, C_1]
  rw [binP, h]; ring

theorem binTransform_eq_comp {n : ℕ} (hn : 0 < n) (f : ℂ[X]) :
    binTransform n f = ∑ k ∈ range (n + 1), (n.choose k : ℂ[X]) *
      C ((f.comp (C (n : ℂ) - C 2 * X)).eval (k : ℂ)) * binP n ^ k *
        (1 - binP n) ^ (n - k) := by
  rw [binTransform, one_sub_binP hn]
  apply sum_congr rfl
  intro k _
  simp only [eval_comp, eval_sub, eval_C, eval_mul, eval_X, C_mul, binP]
  rw [← map_natCast C]

theorem binomial_expectation_descPochhammer {n i : ℕ} (hi : i ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ[X]) * C ((descPochhammer ℂ i).eval (k : ℂ)) *
      binP n ^ k * (1 - binP n) ^ (n - k) = C (n.descFactorial i : ℂ) * binP n ^ i := by
  have h := binomial_descFactorial_sum (R := ℂ[X]) hi (binP n) (1 - binP n)
  simp only [add_sub_cancel, one_pow, mul_one] at h
  rw [map_natCast, ← h]
  apply sum_congr rfl
  intro k _
  rw [descPochhammer_eval_eq_descFactorial, map_natCast]

theorem natDegree_binP {n : ℕ} (hn : 0 < n) : (binP n).natDegree = 1 := by
  unfold binP; compute_degree!; exact_mod_cast hn.ne'

theorem leadingCoeff_binP {n : ℕ} (hn : 0 < n) :
    (binP n).leadingCoeff = -(1 / (2 * n : ℂ)) := by
  rw [leadingCoeff, natDegree_binP hn, binP, coeff_C_mul, coeff_sub, coeff_C, coeff_X_one]
  simp

/-- Lemma `lem:binomial-transform`(a): the transform preserves degree. -/
theorem natDegree_binTransform__sol {n : ℕ} (hn : 0 < n) {f : ℂ[X]} (hf : f.natDegree ≤ n) :
    (binTransform n f).natDegree = f.natDegree := by
  by_cases hf0 : f = 0
  · subst hf0; simp [binTransform]
  set G := f.comp (C (n : ℂ) - C 2 * X) with hG
  have hlin : (C (n : ℂ) - C 2 * X).natDegree = 1 := by compute_degree!
  have hGdeg : G.natDegree = f.natDegree := by rw [hG, natDegree_comp, hlin, mul_one]
  set j := f.natDegree with hj
  obtain ⟨a, ha⟩ := exists_fallingFactorialTest (K := ℂ) (n := n) (r := j + 1) (by omega) G
    (by rw [degree_lt_iff_coeff_zero]; intro m hm; exact coeff_eq_zero_of_natDegree_lt (by omega))
  have hnz (i : ℕ) (hi : i ≤ n) : (n.descFactorial i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hi))
  have hB : binTransform n f = ∑ i : Fin (j + 1), C (a i) * binP n ^ i.val := by
    rw [binTransform_eq_comp hn f, ← hG, ha, fallingFactorialTest]
    simp only [eval_finsetSum, eval_mul, eval_C, map_sum, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have h := binomial_expectation_descPochhammer (n := n) (show i.val ≤ n by omega)
    calc _ = C (a i / (n.descFactorial i.val : ℂ)) * ∑ k ∈ range (n + 1), (n.choose k : ℂ[X]) *
          C ((descPochhammer ℂ i.val).eval (k : ℂ)) * binP n ^ k * (1 - binP n) ^ (n - k) := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; rw [C_mul]; ring
      _ = _ := by
          rw [h, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ (hnz _ (by omega))]
  have hGj : G.coeff j = a (Fin.last j) / (n.descFactorial j : ℂ) := by
    rw [ha, fallingFactorialTest, finsetSum_coeff, Fin.sum_univ_castSucc]
    rw [sum_eq_zero, zero_add]
    · simp only [Fin.val_last, coeff_C_mul]
      have hm := monic_descPochhammer ℂ j
      rw [Monic, leadingCoeff, descPochhammer_natDegree] at hm
      rw [hm, mul_one]
    · intro i _
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [descPochhammer_natDegree]; simp
  have hGlc : G.coeff j ≠ 0 := by
    have h2 : (C (n : ℂ) - C 2 * X).natDegree ≠ 0 := by rw [hlin]; norm_num
    have hlc := leadingCoeff_comp (p := f) h2
    rw [leadingCoeff, hGdeg] at hlc
    rw [hlc]
    refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf0) (pow_ne_zero _ ?_)
    rw [leadingCoeff, hlin]; simp
  have haj : a (Fin.last j) ≠ 0 := by
    intro h; apply hGlc; rw [hGj, h, zero_div]
  rw [hB]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    rw [natDegree_binP hn, mul_one]; omega
  · rw [finsetSum_coeff, Fin.sum_univ_castSucc, sum_eq_zero, zero_add]
    · simp only [Fin.val_last, coeff_C_mul]
      have hc := coeff_pow_of_natDegree_le (m := j) (natDegree_binP hn).le
      rw [mul_one] at hc
      rw [hc]
      refine mul_ne_zero haj (pow_ne_zero _ ?_)
      have := leadingCoeff_binP hn
      rw [leadingCoeff, natDegree_binP hn] at this
      rw [this]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [hn']
    · intro i _
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      refine (natDegree_pow_le).trans_lt ?_
      rw [natDegree_binP hn, mul_one]; simp

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.natDegree_binTransform__sol := @SymBoolFunc.natDegree_binTransform__sol
