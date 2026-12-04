-- Prove2me | solution 1 for MultiplayerNoCollision.proposition_4a
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:45:55.500149+00:00
-- url     : https://prove2.me/submissions/7689fc23-266a-40c2-96e0-b54e6288ae32

import Mathlib

open MeasureTheory ProbabilityTheory Real

/-- Chernoff bound with a strict inequality for a centred sub-Gaussian variable. -/
theorem hoeffdingStrict_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {c : NNReal} (hc : 0 < c)
    (h : HasSubgaussianMGF Y c P) (h0 : ∫ ω, Y ω ∂P = 0) {s : ℝ} (hs : 0 < s) :
    P.real {ω | s ≤ Y ω} < Real.exp (-s ^ 2 / (2 * c)) := by
  have hc' : (0 : ℝ) < c := hc
  set l : ℝ := s / c with hl
  set A : Set Ω := {ω | s ≤ Y ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hY
  have hint := h.integrable_exp_mul l
  -- lower bound on A
  have h1 : Real.exp (l * s) * P.real A ≤ ∫ ω in A, Real.exp (l * Y ω) ∂P := by
    have := setIntegral_mono_on (μ := P) (integrableOn_const (C := Real.exp (l * s)))
      hint.integrableOn hAm (fun ω hω => by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hω (div_pos hs hc').le)
    simpa [Measure.real, mul_comm] using this
  -- positive mass below s
  have hpos : 0 < P Aᶜ := by
    by_contra hz
    have hz' : P Aᶜ = 0 := le_antisymm (not_lt.mp hz) bot_le
    have hae : ∀ᵐ ω ∂P, s ≤ Y ω := by
      rw [ae_iff]; simpa [hA, Set.compl_ofPred] using hz'
    have : ∫ ω, s ∂P ≤ ∫ ω, Y ω ∂P := integral_mono_ae (integrable_const _) h.integrable hae
    simp at this; linarith
  have h2 : 0 < ∫ ω in Aᶜ, Real.exp (l * Y ω) ∂P := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
      hint.integrableOn]
    have : Function.support (fun ω => Real.exp (l * Y ω)) = Set.univ := by
      ext ω; simp [(Real.exp_pos _).ne']
    simpa [this] using hpos
  have h3 : ∫ ω, Real.exp (l * Y ω) ∂P ≤ Real.exp (c * l ^ 2 / 2) := h.mgf_le l
  have hsplit := integral_add_compl hAm hint
  have key : Real.exp (l * s) * P.real A < Real.exp (c * l ^ 2 / 2) := by linarith
  have e : Real.exp (c * l ^ 2 / 2) = Real.exp (l * s) * Real.exp (-s ^ 2 / (2 * c)) := by
    rw [← Real.exp_add]; congr 1; rw [hl]; field_simp; ring
  rw [e] at key
  exact lt_of_mul_lt_mul_left key (Real.exp_pos _).le

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ) (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (b : ℝ) (hb : 0 < b) (hX : ∀ k ω, 0 ≤ X k ω ∧ X k ω ≤ b)
    (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t < |(∑ k, X k ω) / n - ∫ ω', (∑ k, X k ω') / n ∂P|} <
      2 * Real.exp (-2 * n * t ^ 2 / b ^ 2) := by
  rcases ht.eq_or_lt with rfl | htp
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, mul_one]
    exact lt_of_le_of_lt measureReal_le_one (by norm_num)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hXint : ∀ k, Integrable (X k) P := fun k =>
    Integrable.of_mem_Icc 0 b (hX_meas k).aemeasurable (ae_of_all _ fun ω => hX k ω)
  set m : Fin n → ℝ := fun k => ∫ ω, X k ω ∂P with hm
  set Y : Fin n → Ω → ℝ := fun k ω => X k ω - m k with hYdef
  set D : Ω → ℝ := fun ω => ∑ k, Y k ω with hD
  have hDm : Measurable D := Finset.measurable_sum _ fun k _ => (hX_meas k).sub measurable_const
  have hYsub : ∀ k, HasSubgaussianMGF (Y k) ((‖b - 0‖₊ / 2) ^ 2) P := fun k =>
    hasSubgaussianMGF_of_mem_Icc (hX_meas k).aemeasurable (ae_of_all _ fun ω => hX k ω)
  have hYind : iIndepFun Y P :=
    hX_indep.comp (fun k x => x - m k) (fun k => measurable_id.sub measurable_const)
  have hDsub : HasSubgaussianMGF D (∑ _k : Fin n, (‖b - 0‖₊ / 2) ^ 2) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hYind (fun k _ => hYsub k)
  have hcoe : ((∑ _k : Fin n, (‖b - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = n * (b / 2) ^ 2 := by
    push_cast; simp [abs_of_pos hb]
  have hcpos : (0 : NNReal) < ∑ _k : Fin n, (‖b - 0‖₊ / 2) ^ 2 := by
    rw [← NNReal.coe_pos, hcoe]; positivity
  have hD0 : ∫ ω, D ω ∂P = 0 := by
    simp only [hD, hYdef]
    rw [integral_finsetSum (f := fun k ω => X k ω - m k) _
      fun k _ => (hXint k).sub (integrable_const (m k))]
    simp [integral_sub (hXint _) (integrable_const _), hm]
  have hmean : ∫ ω', (∑ k, X k ω') / n ∂P = (∑ k, m k) / n := by
    rw [integral_div, integral_finsetSum _ fun k _ => hXint k]
  have hevent : {ω | t < |(∑ k, X k ω) / n - ∫ ω', (∑ k, X k ω') / n ∂P|} ⊆
      {ω | n * t ≤ D ω} ∪ {ω | n * t ≤ (-D) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hmean] at hω
    have hrw : (∑ k, X k ω) / n - (∑ k, m k) / n = D ω / n := by
      simp only [hD, hYdef, Finset.sum_sub_distrib]; ring
    rw [hrw, abs_div, abs_of_pos hnpos, lt_div_iff₀ hnpos] at hω
    rcases le_or_gt 0 (D ω) with h | h
    · left; simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg h] at hω; linarith
    · right; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; rw [abs_of_neg h] at hω; linarith
  have hs : 0 < (n : ℝ) * t := mul_pos hnpos htp
  have hT1 := hoeffdingStrict_tail P hDm hcpos hDsub hD0 hs
  have hT2 := hoeffdingStrict_tail P hDm.neg hcpos hDsub.neg
    (by simp [integral_neg, hD0]) hs
  have hexp : -((n : ℝ) * t) ^ 2 / (2 * ((∑ _k : Fin n, (‖b - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
      -2 * n * t ^ 2 / b ^ 2 := by
    rw [hcoe]; field_simp
  rw [hexp] at hT1 hT2
  calc _ ≤ P.real ({ω | n * t ≤ D ω} ∪ {ω | n * t ≤ (-D) ω}) := measureReal_mono hevent
    _ ≤ P.real {ω | n * t ≤ D ω} + P.real {ω | n * t ≤ (-D) ω} := measureReal_union_le _ _
    _ < _ := by linarith
