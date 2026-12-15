-- Prove2me | solution 1 for QubitPhaseEst.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:20:57.178313+00:00
-- url     : https://prove2.me/submissions/1515a897-bebd-4c1e-9692-31195e1e754b

import Mathlib
import Definitions.hex_e2.hex_59.Def_QubitPhaseEst_avgCost

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

lemma mz_eq {N : ℕ} (x : Qb N) :
    mz x = (N : ℝ) / 2 - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℝ) := by
  unfold mz
  have : ∀ k, (if x k = 0 then (1 / 2 : ℝ) else -1 / 2) = 1 / 2 - (if x k ≠ 0 then 1 else 0) := by
    intro k; by_cases h : x k = 0 <;> simp [h] <;> norm_num
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_boole]
  simp [div_eq_mul_inv]

lemma mz_sub_int {N : ℕ} (x y : Qb N) : ∃ n : ℤ, mz x - mz y = n := by
  refine ⟨((Finset.univ.filter (fun k => y k ≠ 0)).card : ℤ) - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℤ), ?_⟩
  rw [mz_eq x, mz_eq y]; push_cast; ring

/-- G -/
noncomputable def G {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (s : ℝ) : ℂ :=
  ∑ x, ∑ y, R x y * ξ y x * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I)

lemma phase_conj_entry {N : ℕ} (φ : ℝ) (M : Matrix (Qb N) (Qb N) ℂ) (x y : Qb N) :
    (phaseShift N φ * M * (phaseShift N φ)ᴴ) x y =
      Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) * M x y *
        Complex.exp ((φ : ℂ) * (mz y : ℂ) * Complex.I) := by
  have h : phaseShift N φ = Matrix.diagonal fun x => Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) := rfl
  rw [h, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  congr 1
  show (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma trace_phase {N : ℕ} (a b : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (phaseShift N a * R * (phaseShift N a)ᴴ * (phaseShift N b * ξ * (phaseShift N b)ᴴ))
      = G R ξ (b - a) := by
  unfold G
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [phase_conj_entry, phase_conj_entry]
  have : Complex.exp (((((b - a) * (mz x - mz y) : ℝ)) : ℂ) * Complex.I) =
    Complex.exp (-((a : ℂ) * (mz x : ℂ)) * Complex.I) * Complex.exp ((a : ℂ) * (mz y : ℂ) * Complex.I) *
      Complex.exp (-((b : ℂ) * (mz y : ℂ)) * Complex.I) * Complex.exp ((b : ℂ) * (mz x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [this]; ring


lemma phaseShift_zero (N : ℕ) : phaseShift N 0 = 1 := by
  unfold phaseShift; simp [Matrix.diagonal_one]

lemma trace_RUξU {N : ℕ} (s : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ) = G R ξ s := by
  have := trace_phase 0 s R ξ
  rw [phaseShift_zero] at this
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, sub_zero] at this
  rw [← this]; simp only [Matrix.mul_assoc, Matrix.one_mul]

lemma G_periodic {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) : Function.Periodic (G R ξ) (2 * Real.pi) := by
  intro s
  unfold G
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨n, hn⟩ := mz_sub_int x y
  congr 1
  have : (((s + 2 * Real.pi) * (mz x - mz y) : ℝ) : ℂ) * Complex.I =
      (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I) + (n * (2 * Real.pi * Complex.I)) := by
    have hnC : (mz x : ℂ) - (mz y : ℂ) = n := by exact_mod_cast hn
    push_cast
    linear_combination (2 * (Real.pi:ℂ) * Complex.I) * hnC
  rw [this, Complex.exp_add]
  have h2 : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I n
    rw [← this]
  rw [h2, mul_one]

theorem eq_5 {N : ℕ} (C : ℝ → ℝ) (hC : Continuous C) (hper : ∀ φ, C (φ + 2 * Real.pi) = C φ)
    (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    avgCost C R ξ =
      (1 / (2 * Real.pi)) * ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        C (-φ') * (Matrix.trace (R * phaseShift N φ' * ξ * (phaseShift N φ')ᴴ)).re := by
  set F : ℝ → ℝ := fun s => C (-s) * (G R ξ s).re with hF
  have hFper : Function.Periodic F (2 * Real.pi) := by
    intro s
    simp only [hF]
    rw [G_periodic R ξ s]
    congr 1
    have := hper (-(s + 2 * Real.pi))
    rw [← this]; congr 1; ring
  have h1 : ∀ φ : ℝ, (∫ φ' in (0 : ℝ)..(2 * Real.pi),
      C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re) = ∫ s in (0 : ℝ)..(2 * Real.pi), F s := by
    intro φ
    have : ∀ φ' : ℝ, C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re = F (φ' - φ) := by
      intro φ'
      rw [trace_phase]; simp only [hF]; congr 2; ring
    simp_rw [this]
    rw [intervalIntegral.integral_comp_sub_right F φ]
    have := hFper.intervalIntegral_add_eq (-φ) 0
    simp only [zero_add] at this
    rw [show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, zero_sub, this]
  unfold avgCost
  simp_rw [h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have : ∀ s, C (-s) * (Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ)).re = F s := by
    intro s; rw [trace_RUξU]
  simp_rw [this]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp


lemma intExp (t : ℤ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (((t : ℂ) * Complex.I) * (s : ℂ)) =
      if t = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hc : ((t : ℂ) * Complex.I) ≠ 0 := by
      simp [ht]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (((t : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I t]; congr 1; push_cast; ring
    rw [this]; simp [ht]

lemma cosExp (n : ℤ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), (Real.cos s : ℂ) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) =
      if n = 1 ∨ n = -1 then (Real.pi : ℂ) else 0 := by
  have h : ∀ s : ℝ, (Real.cos s : ℂ) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) =
      (1/2 : ℂ) * (Complex.exp ((((n + 1 : ℤ) : ℂ) * Complex.I) * (s : ℂ)) +
        Complex.exp ((((n - 1 : ℤ) : ℂ) * Complex.I) * (s : ℂ))) := by
    intro s
    rw [Complex.ofReal_cos, Complex.cos]
    have e1 : Complex.exp (((n + 1 : ℤ) : ℂ) * Complex.I * (s : ℂ)) =
        Complex.exp (↑s * Complex.I) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((n - 1 : ℤ) : ℂ) * Complex.I * (s : ℂ)) =
        Complex.exp (-(↑s) * Complex.I) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intExp, intExp]
  · by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h2 : n = -1
      · subst h2; simp
      · have a1 : n + 1 ≠ 0 := by omega
        have a2 : n - 1 ≠ 0 := by omega
        simp [h1, h2, a1, a2]
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma cosK {N : ℕ} (x y : Qb N) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), (Real.cos s : ℂ) * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I)
      = if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0 := by
  obtain ⟨n, hn⟩ := mz_sub_int x y
  have : ∀ s : ℝ, (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I) = ((n : ℂ) * Complex.I) * (s : ℂ) := by
    intro s; rw [hn]; push_cast; ring
  simp_rw [this]
  rw [cosExp, hn]
  have e1 : ((n : ℝ) = 1) ↔ n = 1 := by norm_cast
  have e2 : ((n : ℝ) = -1) ↔ n = -1 := by
    constructor
    · intro h; exact_mod_cast h
    · intro h; subst h; simp
  simp only [e1, e2]

lemma alg10 {N : ℕ} (T : Qb N → Qb N → ℂ) (hT : ∀ x y, T y x = (starRingEnd ℂ) (T x y)) :
    1 / (2 * Real.pi) * (∑ x, ∑ y, T x y * (if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0)).re
      = (∑ x, ∑ y, if mz y = mz x + 1 then T y x else 0).re := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsplit : (∑ x, ∑ y, T x y * (if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0))
      = (Real.pi : ℂ) * ((∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) +
          (∑ x, ∑ y, if mz x - mz y = -1 then T x y else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a : mz x - mz y = 1
    · have : ¬ (mz x - mz y = -1) := by intro h; linarith
      rw [if_pos (Or.inl a), if_pos a, if_neg this]; ring
    · by_cases b : mz x - mz y = -1
      · rw [if_pos (Or.inr b), if_neg a, if_pos b]; ring
      · rw [if_neg (by tauto), if_neg a, if_neg b]; ring
  have hS : (∑ x, ∑ y, if mz y = mz x + 1 then T y x else 0) = (∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : mz y = mz x + 1
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h, if_neg (by intro h'; apply h; linarith)]
  have hA2 : (∑ x, ∑ y, if mz x - mz y = -1 then T x y else 0) =
      (starRingEnd ℂ) (∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) := by
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : mz x - mz y = -1
    · rw [if_pos h, if_pos (by linarith), hT]
    · rw [if_neg h, if_neg (by intro h'; apply h; linarith)]; simp
  rw [hsplit, hS, hA2]
  set A := (∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) with hA
  have : ((Real.pi : ℂ) * (A + (starRingEnd ℂ) A)).re = 2 * Real.pi * A.re := by
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]; ring
  rw [this]; field_simp


theorem eq_10 {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hR : R.IsHermitian) (hξ : ξ.IsHermitian) :
    avgCost Real.cos R ξ = (∑ x, ∑ y, if mz y = mz x + 1 then ξ x y * R y x else 0).re := by
  rw [eq_5 Real.cos Real.continuous_cos (fun φ => Real.cos_add_two_pi φ) R ξ]
  let f : Qb N → Qb N → ℝ → ℂ := fun x y s =>
    (R x y * ξ y x) * ((Real.cos s : ℂ) * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I))
  have hfc : ∀ x y, Continuous (f x y) := by intro x y; simp only [f]; fun_prop
  have hint : ∀ x y, IntervalIntegrable (f x y) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun x y => (hfc x y).intervalIntegrable _ _
  have h1 : ∀ s : ℝ, Real.cos (-s) * (Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ)).re
      = (∑ x, ∑ y, f x y s).re := by
    intro s
    rw [trace_RUξU, Real.cos_neg]
    unfold G
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [f]; ring
  simp_rw [h1]
  have hI1 : ∀ x, IntervalIntegrable (fun s => ∑ y, f x y s) MeasureTheory.volume 0 (2 * Real.pi) := by
    intro x
    exact (continuous_finset_sum _ (fun y _ => hfc x y)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun s => ∑ x, ∑ y, f x y s) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_finset_sum _ (fun x _ => continuous_finset_sum _ (fun y _ => hfc x y))).intervalIntegrable _ _
  have h2 : (∫ s in (0 : ℝ)..(2 * Real.pi), (∑ x, ∑ y, f x y s).re)
      = (∑ x, ∑ y, (R x y * ξ y x) * (if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0)).re := by
    have := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
      (f := fun s : ℝ => ∑ x, ∑ y, f x y s) hI2
    simp only [RCLike.re_to_complex] at this
    rw [this]
    congr 1
    rw [intervalIntegral.integral_finsetSum (fun x _ => hI1 x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun y _ => hint x y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [f]
    rw [intervalIntegral.integral_const_mul, cosK]
  rw [h2]
  have hT : ∀ x y : Qb N, (fun x y => R x y * ξ y x) y x = (starRingEnd ℂ) ((fun x y => R x y * ξ y x) x y) := by
    intro x y
    simp only [map_mul]
    have e1 : (starRingEnd ℂ) (R x y) = R y x := by
      have := hR.apply y x
      simpa using this
    have e2 : (starRingEnd ℂ) (ξ y x) = ξ x y := by
      have := hξ.apply x y
      simpa using this
    rw [e1, e2]
  have := alg10 (fun x y => R x y * ξ y x) hT
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_comm]

end QubitPhaseEst

open QubitPhaseEst

theorem solution {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hR : R.IsHermitian) (hξ : ξ.IsHermitian) :
    avgCost Real.cos R ξ = (∑ x, ∑ y, if mz y = mz x + 1 then ξ x y * R y x else 0).re :=
  QubitPhaseEst.eq_10 R ξ hR hξ
