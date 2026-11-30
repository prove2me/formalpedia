-- Prove2me | solution 1 for FoundationsML.MultiClass.relative_chernoff_lower_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:20:38.513837+00:00
-- url     : https://prove2.me/submissions/60c0b1ed-2160-4089-828c-f455a50ee23a

import Mathlib

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (X : Fin m → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : ∀ i, ∫ ω, X i ω ∂P = p)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    P.real {ω | ∑ i, X i ω ≤ (1 - γ) * p * m} ≤ Real.exp (-(m * p * γ ^ 2) / 2) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one
  have hp0 : 0 ≤ p := by
    rw [← hp ⟨0, hm⟩]
    exact integral_nonneg fun ω => (hX01 _ ω).1
  set t : ℝ := -γ with ht
  set S : Ω → ℝ := fun ω => ∑ i, X i ω with hS
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hX i
  have hSI : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) m := by
    intro ω
    constructor
    · exact sum_nonneg fun i _ => (hX01 i ω).1
    · have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => (hX01 i ω).2
      simpa using this
  have hint : Integrable (fun ω => Real.exp (t * S ω)) P :=
    integrable_exp_mul_of_mem_Icc hSm.aemeasurable (ae_of_all _ hSI)
  have hch := measure_le_le_exp_mul_mgf (μ := P) (X := S) ((1 - γ) * p * m)
    (by rw [ht]; linarith) hint
  -- mgf of the sum
  have hmgf : mgf S P t = ∏ i, mgf (X i) P t := by
    have := hind.mgf_sum (t := t) hX univ
    convert this using 2
    funext ω; simp [hS]
  -- mgf of one term
  have hone : ∀ i, mgf (X i) P t ≤ Real.exp (p * (Real.exp t - 1)) := by
    intro i
    have hXint : Integrable (X i) P := Integrable.of_mem_Icc 0 1 (hX i).aemeasurable (ae_of_all _ (hX01 i))
    have hpt : ∀ ω, Real.exp (t * X i ω) ≤ 1 - X i ω + X i ω * Real.exp t := by
      intro ω
      obtain ⟨h0, h1⟩ := hX01 i ω
      have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (by linarith : 0 ≤ 1 - X i ω) h0
        (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
      rw [mul_comm t]; linarith
    have hle : mgf (X i) P t ≤ ∫ ω, (1 - X i ω + X i ω * Real.exp t) ∂P := by
      unfold mgf
      refine integral_mono ?_ ?_ hpt
      · exact integrable_exp_mul_of_mem_Icc (hX i).aemeasurable (ae_of_all _ (hX01 i))
      · exact ((integrable_const 1).sub hXint).add (hXint.mul_const _)
    have heq : ∫ ω, (1 - X i ω + X i ω * Real.exp t) ∂P = 1 - p + p * Real.exp t := by
      have i1 : Integrable (fun ω => (1 : ℝ) - X i ω) P := (integrable_const 1).sub hXint
      have i2 : Integrable (fun ω => X i ω * Real.exp t) P := hXint.mul_const _
      rw [integral_add i1 i2, integral_sub (integrable_const 1) hXint, integral_mul_const, hp i]
      simp
    rw [heq] at hle
    have := Real.add_one_le_exp (p * (Real.exp t - 1))
    linarith
  have hprod : ∏ i, mgf (X i) P t ≤ Real.exp (m * (p * (Real.exp t - 1))) := by
    calc ∏ i, mgf (X i) P t ≤ ∏ _i : Fin m, Real.exp (p * (Real.exp t - 1)) :=
          prod_le_prod (fun i _ => mgf_nonneg) fun i _ => hone i
      _ = Real.exp (m * (p * (Real.exp t - 1))) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  -- the elementary inequality `e^{-γ} ≤ 1 - γ + γ²/2`
  have hexp : Real.exp (-γ) ≤ 1 - γ + γ ^ 2 / 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg hγ0
    have hq : 0 < 1 - γ + γ ^ 2 / 2 := by nlinarith [sq_nonneg (γ - 1)]
    have key : 1 ≤ (1 - γ + γ ^ 2 / 2) * Real.exp γ := by
      have : (1 - γ + γ ^ 2 / 2) * (1 + γ + γ ^ 2 / 2) ≤ (1 - γ + γ ^ 2 / 2) * Real.exp γ :=
        mul_le_mul_of_nonneg_left h1 hq.le
      nlinarith [sq_nonneg (γ ^ 2)]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos γ)]
    linarith [mul_comm (Real.exp γ) (1 - γ + γ ^ 2 / 2)]
  have hS' : {ω | ∑ i, X i ω ≤ (1 - γ) * p * m} = {ω | S ω ≤ (1 - γ) * p * m} := rfl
  rw [hS']
  calc P.real {ω | S ω ≤ (1 - γ) * p * m}
      ≤ Real.exp (-t * ((1 - γ) * p * m)) * mgf S P t := hch
    _ ≤ Real.exp (-t * ((1 - γ) * p * m)) * Real.exp (m * (p * (Real.exp t - 1))) := by
        rw [hmgf]; exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (γ * (1 - γ) * p * m + m * p * (Real.exp (-γ) - 1)) := by
        rw [← Real.exp_add, ht]; ring_nf
    _ ≤ Real.exp (-(m * p * γ ^ 2) / 2) := by
        apply Real.exp_le_exp.2
        have hmp : 0 ≤ (m : ℝ) * p := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith [hexp] : Real.exp (-γ) - 1 ≤ -γ + γ ^ 2 / 2) hmp
        nlinarith
