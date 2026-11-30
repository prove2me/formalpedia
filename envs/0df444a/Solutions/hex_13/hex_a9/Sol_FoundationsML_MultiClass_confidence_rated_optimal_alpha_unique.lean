-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_optimal_alpha_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:06:06.408721+00:00
-- url     : https://prove2.me/submissions/d6dc68d3-0ea4-4bae-be03-7500414fa8f1

import Mathlib

theorem solution (m : ℕ) (D u : Fin m → ℝ) (hD : ∀ i, 0 < D i)
    (hpos : ∃ i, 0 < u i) (hneg : ∃ i, u i < 0) :
    (∃! a : ℝ, ∀ b : ℝ,
      ∑ i, D i * Real.exp (-(a * u i)) ≤ ∑ i, D i * Real.exp (-(b * u i))) ∧
    (∀ a : ℝ, (∀ b : ℝ, ∑ i, D i * Real.exp (-(a * u i)) ≤ ∑ i, D i * Real.exp (-(b * u i))) →
      ∑ i, D i * Real.exp (-(a * u i)) / (∑ j, D j * Real.exp (-(a * u j))) * u i = 0) := by
  set Z : ℝ → ℝ := fun a => ∑ i, D i * Real.exp (-(a * u i)) with hZdef
  obtain ⟨ip, hip⟩ := hpos
  obtain ⟨jn, hjn⟩ := hneg
  have hZpos : ∀ a, 0 < Z a := fun a =>
    Finset.sum_pos (fun i _ => mul_pos (hD i) (Real.exp_pos _)) ⟨ip, Finset.mem_univ _⟩
  have hterm : ∀ a k, D k * Real.exp (-(a * u k)) ≤ Z a := by
    intro a k
    simp only [hZdef]
    exact Finset.single_le_sum (f := fun i => D i * Real.exp (-(a * u i)))
      (fun i _ => (mul_pos (hD i) (Real.exp_pos _)).le) (Finset.mem_univ k)
  have hcont : Continuous Z := by rw [hZdef]; fun_prop
  -- derivative
  have hderiv : ∀ a, HasDerivAt Z (∑ i, D i * (Real.exp (-(a * u i)) * (-u i))) a := by
    intro a
    have : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasDerivAt (fun a => D i * Real.exp (-(a * u i)))
        (D i * (Real.exp (-(a * u i)) * (-u i))) a := by
      intro i _
      have h1 : HasDerivAt (fun a : ℝ => -(a * u i)) (-u i) a := by
        have h0 := ((hasDerivAt_id a).mul_const (u i)).neg
        refine h0.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
        · simp
        · exact Filter.Eventually.of_forall fun x => by simp
      exact (h1.exp).const_mul (D i)
    have := HasDerivAt.fun_sum this
    simpa [hZdef] using this
  -- strict midpoint convexity
  have hmid : ∀ a b, a ≠ b → Z ((a + b) / 2) < (Z a + Z b) / 2 := by
    intro a b hab
    have hle : ∀ i, D i * Real.exp (-((a + b) / 2 * u i)) ≤
        (D i * Real.exp (-(a * u i)) + D i * Real.exp (-(b * u i))) / 2 := by
      intro i
      have := convexOn_exp.2 (Set.mem_univ (-(a * u i))) (Set.mem_univ (-(b * u i)))
        (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at this
      have e : 1 / 2 * -(a * u i) + 1 / 2 * -(b * u i) = -((a + b) / 2 * u i) := by ring
      rw [e] at this
      nlinarith [hD i]
    have hlt : D ip * Real.exp (-((a + b) / 2 * u ip)) <
        (D ip * Real.exp (-(a * u ip)) + D ip * Real.exp (-(b * u ip))) / 2 := by
      have hne : -(a * u ip) ≠ -(b * u ip) := by
        intro h
        apply hab
        have : a * u ip = b * u ip := by linarith
        exact mul_right_cancel₀ hip.ne' this
      have := strictConvexOn_exp.2 (Set.mem_univ (-(a * u ip))) (Set.mem_univ (-(b * u ip))) hne
        (show (0:ℝ) < 1 / 2 by norm_num) (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at this
      have e : 1 / 2 * -(a * u ip) + 1 / 2 * -(b * u ip) = -((a + b) / 2 * u ip) := by ring
      rw [e] at this
      nlinarith [hD ip]
    have := Finset.sum_lt_sum (fun i _ => hle i) ⟨ip, Finset.mem_univ _, hlt⟩
    simp only [hZdef]
    rw [← Finset.sum_div, Finset.sum_add_distrib] at this
    exact this
  -- coercivity
  set S := Z 0 with hS
  have hlarge : ∀ a, S / (D jn * (-u jn)) < a → S < Z a := by
    intro a ha
    have hc : 0 < D jn * (-u jn) := mul_pos (hD jn) (by linarith)
    have h1 : 1 + (-(a * u jn)) ≤ Real.exp (-(a * u jn)) := by
      have := Real.add_one_le_exp (-(a * u jn)); linarith
    have h2 : S < D jn * (-u jn) * a := by rwa [div_lt_iff₀ hc, mul_comm] at ha
    have h3 : D jn * (1 + (-(a * u jn))) ≤ D jn * Real.exp (-(a * u jn)) :=
      mul_le_mul_of_nonneg_left h1 (hD jn).le
    have := hterm a jn
    nlinarith [hD jn]
  have hsmall : ∀ a, a < -(S / (D ip * u ip)) → S < Z a := by
    intro a ha
    have hc : 0 < D ip * u ip := mul_pos (hD ip) hip
    have h1 : 1 + (-(a * u ip)) ≤ Real.exp (-(a * u ip)) := by
      have := Real.add_one_le_exp (-(a * u ip)); linarith
    have h2 : S < D ip * u ip * (-a) := by
      have : S / (D ip * u ip) < -a := by linarith
      rwa [div_lt_iff₀ hc, mul_comm] at this
    have h3 : D ip * (1 + (-(a * u ip))) ≤ D ip * Real.exp (-(a * u ip)) :=
      mul_le_mul_of_nonneg_left h1 (hD ip).le
    have := hterm a ip
    nlinarith [hD ip]
  set A := max (S / (D jn * (-u jn))) (S / (D ip * u ip)) + 1 with hA
  have hA1 : S / (D jn * (-u jn)) < A := by rw [hA]; linarith [le_max_left (S / (D jn * (-u jn))) (S / (D ip * u ip))]
  have hA2 : S / (D ip * u ip) < A := by rw [hA]; linarith [le_max_right (S / (D jn * (-u jn))) (S / (D ip * u ip))]
  obtain ⟨a0, ha0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by
      have : 0 ≤ S / (D jn * (-u jn)) := div_nonneg (hZpos 0).le (mul_pos (hD jn) (by linarith)).le
      linarith : -A ≤ A)) hcont.continuousOn
  have h0mem : (0:ℝ) ∈ Set.Icc (-A) A := by
    have : 0 ≤ S / (D jn * (-u jn)) := div_nonneg (hZpos 0).le (mul_pos (hD jn) (by linarith)).le
    constructor <;> linarith
  have hglob : ∀ b, Z a0 ≤ Z b := by
    intro b
    by_cases hb : b ∈ Set.Icc (-A) A
    · exact hmin hb
    · have h0 : Z a0 ≤ Z 0 := hmin h0mem
      simp only [Set.mem_Icc, not_and_or, not_le] at hb
      rcases hb with hb | hb
      · have := hsmall b (by linarith); simp only [hS] at this; linarith
      · have := hlarge b (by linarith); simp only [hS] at this; linarith
  refine ⟨⟨a0, hglob, fun b hb => ?_⟩, ?_⟩
  · by_contra hne
    have := hmid b a0 hne
    have h1 := hb ((b + a0) / 2)
    have h2 := hglob b
    have h3 := hb a0
    linarith
  · intro a ha
    have hloc : IsLocalMin Z a := Filter.Eventually.of_forall fun b => ha b
    have h0 := hloc.hasDerivAt_eq_zero (hderiv a)
    have e : ∑ i, D i * Real.exp (-(a * u i)) / Z a * u i =
        -(∑ i, D i * (Real.exp (-(a * u i)) * (-u i))) / Z a := by
      have hz := (hZpos a).ne'
      rw [eq_div_iff hz, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
      try ring
    change ∑ i, D i * Real.exp (-(a * u i)) / Z a * u i = 0
    rw [e, h0]; simp
