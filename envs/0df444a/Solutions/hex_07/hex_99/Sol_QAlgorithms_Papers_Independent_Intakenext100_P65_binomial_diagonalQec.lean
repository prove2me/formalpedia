-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.binomial_diagonalQec
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:43:19.96296+00:00
-- url     : https://prove2.me/submissions/f5f71b22-3b3a-48c3-bf02-e88bad1ad62e

import Definitions.hex_df.hex_9b.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

open Finset Polynomial
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Intakenext100.P65

noncomputable section

private abbrev onGrid (N S k : ℕ) : Prop :=
  k % (S + 1) = 0 ∧ k / (S + 1) ≤ N + 1

private theorem grid_eq (N S k : ℕ) (h : onGrid N S k) :
    (S + 1) * (k / (S + 1)) = k := by
  have hk := Nat.div_add_mod k (S + 1)
  unfold onGrid at h
  simpa [h.1] using hk

-- The spacing is positive, so at most one binomial term contributes at each occupation.
private theorem generator_coeff (N S k : ℕ) (minus : Bool) :
    (binomialGenerator N S minus).coeff k =
      if onGrid N S k then
        (if minus then -1 else (1 : ℝ)) ^ (k / (S + 1)) *
          ((N + 1).choose (k / (S + 1)) : ℝ) / 2 ^ (N + 1)
      else 0 := by
  classical
  let s : ℝ := if minus then -1 else 1
  have expand : binomialGenerator N S minus =
      ∑ j ∈ range (N + 2), C (s ^ j * ((N + 1).choose j : ℝ) / 2 ^ (N + 1)) *
        X ^ ((S + 1) * j) := by
    unfold binomialGenerator
    change (C (1 / 2) * (1 + C s * X ^ (S + 1))) ^ (N + 1) = _
    rw [mul_pow, add_comm (1 : Polynomial ℝ), add_pow, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, ← C_eq_natCast]
    calc
      C ((1 / 2 : ℝ) ^ (N + 1)) * (C (s ^ j) * X ^ ((S + 1) * j) * C ↑((N + 1).choose j)) =
          (C ((1 / 2 : ℝ) ^ (N + 1)) * C (s ^ j) * C ↑((N + 1).choose j)) *
            X ^ ((S + 1) * j) := by ring
      _ = _ := by rw [← map_mul, ← map_mul, div_pow, one_pow]; congr 2; ring
  rw [expand, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  have grid_of_eq (j : ℕ) (hj : j ∈ range (N + 2)) (he : (S + 1) * j = k) :
      onGrid N S k ∧ k / (S + 1) = j := by
    have hdiv : ((S + 1) * j) / (S + 1) = j := by simp [Nat.mul_comm (S + 1) j]
    have hmod : ((S + 1) * j) % (S + 1) = 0 := by simp
    rw [mem_range] at hj
    subst k
    exact ⟨⟨hmod, by omega⟩, hdiv⟩
  by_cases h : onGrid N S k
  · rw [if_pos h, sum_eq_single (k / (S + 1))]
    · rw [if_pos (grid_eq N S k h).symm]
    · intro j hj hne
      exact if_neg fun he => hne (grid_of_eq j hj he.symm).2.symm
    · exact fun hk => (hk (mem_range.mpr (Nat.lt_succ_of_le h.2))).elim
  · rw [if_neg h]
    exact sum_eq_zero fun j hj => if_neg fun he => h (grid_of_eq j hj he.symm).1

private def parityAmplitude (N S : ℕ) (mu : Fin 2) (k : ℕ) : ℝ :=
  if onGrid N S k then
    (1 + (-1 : ℝ) ^ mu.val * (-1 : ℝ) ^ (k / (S + 1))) *
      (Real.sqrt ((N + 1).choose (k / (S + 1))) / Real.sqrt (2 ^ (N + 1))) / Real.sqrt 2
  else 0

private theorem parity_eq (N S : ℕ) (mu : Fin 2) (k : ℕ) :
    binomialParity N S mu k = (parityAmplitude N S mu k : ℂ) := by
  classical
  by_cases h : onGrid N S k
  · simp only [binomialParity, parityAmplitude, if_pos h, binomialCodeCoordinates,
      dif_pos h, antipodal, Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero]
    push_cast
    ring
  · simp only [binomialParity, parityAmplitude, if_neg h, binomialCodeCoordinates,
      dif_neg h, mul_zero, add_zero, zero_div, Complex.ofReal_zero]

-- Taking the half-sum of the probabilities removes the parity sign.
-- Taking the half-difference multiplies the binomial weight by that sign.
private theorem parity_sq (N S k : ℕ) (minus : Bool) :
    (parityAmplitude N S 0 k ^ 2 + (if minus then -1 else 1) *
      parityAmplitude N S 1 k ^ 2) / 2 = (binomialGenerator N S minus).coeff k := by
  classical
  rw [generator_coeff]
  by_cases h : onGrid N S k
  · simp only [parityAmplitude, if_pos h, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_mul, neg_one_mul]
    let e := (-1 : ℝ) ^ (k / (S + 1))
    have he : e ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hchoose : 0 ≤ ((N + 1).choose (k / (S + 1)) : ℝ) := by positivity
    have htwo : 0 ≤ (2 : ℝ) ^ (N + 1) := by positivity
    simp only [div_pow, mul_pow, Real.sq_sqrt hchoose, Real.sq_sqrt htwo,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    change ((1 + e) ^ 2 * _ / 2 + (if minus then -1 else 1) * ((1 + -e) ^ 2 * _ / 2)) / 2 = _
    cases minus <;> simp only [Bool.false_eq_true, if_false, if_true, one_pow]
    · ring_nf at he ⊢
      rw [he]
      ring
    · ring
  · simp [parityAmplitude, h]

private theorem loss_sq (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) (l n : ℕ) :
    lossCoefficient g l (n + l) ^ 2 = g ^ l * ((n + l).choose l : ℝ) * (1 - g) ^ n := by
  rw [lossCoefficient, if_pos (Nat.le_add_left l n), Nat.add_sub_cancel, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), pow_right_comm (Real.sqrt g), Real.sq_sqrt hg0.le,
    pow_right_comm (Real.sqrt (1 - g)), Real.sq_sqrt (by linarith)]
  ring

private theorem grid_of_large_false (N S l n : ℕ) (hn : (S + 1) * (N + 1) < n) :
    ¬ onGrid N S (n + l) := by
  intro h
  have hle := Nat.mul_le_mul_left (S + 1) h.2
  rw [grid_eq N S (n + l) h] at hle
  omega

-- The occupation before loss is n + l, so the original support bound also bounds n.
private theorem diagonal_sum (N S l : ℕ) (g : ℝ) (mu : Fin 2) :
    qecBlock (binomialParity N S) g l l mu mu =
      ((∑ n ∈ range ((S + 1) * (N + 1) + 1),
        lossCoefficient g l (n + l) ^ 2 * parityAmplitude N S mu (n + l) ^ 2 : ℝ) : ℂ) := by
  classical
  unfold qecBlock fockInner
  rw [tsum_eq_sum (s := range ((S + 1) * (N + 1) + 1))]
  · push_cast
    refine sum_congr rfl fun n _ => ?_
    rw [lossVector, parity_eq]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · intro n hn
    simp only [mem_range, not_lt] at hn
    simp [lossVector, parity_eq, parityAmplitude, grid_of_large_false N S l n (by omega : _ < n)]

-- Differentiation shifts coefficients by l and multiplies by a falling factorial.
private theorem derivative_eval (N S l : ℕ) (g : ℝ) (minus : Bool) :
    (((derivative : Polynomial ℝ → Polynomial ℝ)^[l])
      (binomialGenerator N S minus)).eval (1 - g) =
      ∑ n ∈ range ((S + 1) * (N + 1) + 1),
        ((l.factorial : ℝ) * ((n + l).choose l : ℝ) *
          (binomialGenerator N S minus).coeff (n + l)) * (1 - g) ^ n := by
  let p := ((derivative : Polynomial ℝ → Polynomial ℝ)^[l]) (binomialGenerator N S minus)
  have hcoeff (n : ℕ) : p.coeff n = (l.factorial : ℝ) * ((n + l).choose l : ℝ) *
      (binomialGenerator N S minus).coeff (n + l) := by
    dsimp [p]
    rw [coeff_iterate_derivative, Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, Nat.cast_mul]
  change p.eval (1 - g) = _
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp_rw [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← hcoeff]
  refine sum_subset (fun n hn => ?_) (fun n _ hn => by simp [notMem_support_iff.mp hn])
  rw [mem_range]
  by_contra! hn'
  have hzero : (binomialGenerator N S minus).coeff (n + l) = 0 := by
    classical
    rw [generator_coeff, if_neg (grid_of_large_false N S l n (by omega))]
  exact (mem_support_iff.mp hn) (by rw [hcoeff, hzero, mul_zero])

private theorem diagonal_identity (N S l : ℕ) (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1)
    (minus : Bool) :
    ((qecBlock (binomialParity N S) g l l 0 0 + (if minus then -1 else 1) *
      qecBlock (binomialParity N S) g l l 1 1) / 2).re =
      g ^ l / l.factorial * (((derivative : Polynomial ℝ → Polynomial ℝ)^[l])
        (binomialGenerator N S minus)).eval (1 - g) := by
  classical
  simp only [diagonal_sum]
  have hsign : (if minus then -1 else (1 : ℂ)) = Complex.ofReal (if minus then -1 else (1 : ℝ)) := by
    cases minus <;> simp
  rw [hsign, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [mul_sum, ← sum_add_distrib, sum_div, derivative_eval, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have h := parity_sq N S (n + l) minus
  rw [← h, loss_sq g hg0 hg1]
  have hfac : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem solution (N S l : ℕ) (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) :
    qecC (binomialParity N S) g l l =
      g ^ l / Nat.factorial l *
        (((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[l])
          (binomialGenerator N S false)).eval (1 - g) ∧
    qecZ (binomialParity N S) g l l =
      g ^ l / Nat.factorial l *
        (((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[l])
          (binomialGenerator N S true)).eval (1 - g) := by
  constructor
  · simpa [qecC] using diagonal_identity N S l g hg0 hg1 false
  · simpa [qecZ, sub_eq_add_neg] using diagonal_identity N S l g hg0 hg1 true
