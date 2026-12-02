-- Prove2me | solution 1 for MultiplayerNoCollision.proposition_4b
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:48:01.484184+00:00
-- url     : https://prove2.me/submissions/df6bac59-3ae2-4401-a46e-d434b0801a4e

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace MultiplayerNoCollision

open MeasureTheory ProbabilityTheory

/-- **Proposition 4(b) (multiplicative Chernoff bound, lower tail, strict form).**
Lugosi, Mehrabian, *Multiplayer bandits without observing collision information*,
arXiv:1808.08416v2, Proposition 4(b), p.9 (citing [20, Theorem 2.3]): "Let the random variables
`X_1, …, X_n` be independent, with `0 ≤ X_k ≤ b` for each `k` and some fixed `b`. Let
`µ̂ = ∑ X_k / n` and `µ = E µ̂`. Then we have, … (b) and if `b = 1`, then for any `ε > 0`,
`P{µ̂ < (1 − ε)µ} < exp(−ε²nµ/2)`."

**Formalization Note.** This item states part (b) under the shared hypotheses of Proposition 4 with
`b = 1`. `n ≥ 1` (the average divides by `n`) is stated explicitly. The random variables are
measurable with `0 ≤ X_k ≤ 1` at every outcome; independence is `iIndepFun`. The probability is
`P.real`. Both the event `µ̂ < (1 − ε)µ` and the bound are strict, as printed. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ) (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (hX : ∀ k ω, 0 ≤ X k ω ∧ X k ω ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | (∑ k, X k ω) / n < (1 - ε) * ∫ ω', (∑ k, X k ω') / n ∂P} <
      Real.exp (-(ε ^ 2 * n * ∫ ω', (∑ k, X k ω') / n ∂P) / 2)  := by
  classical
  have calcLs : ∀ u : ℝ, 0 < u → u < 1 → u ^ 2 / 2 < (1 - u) * Real.log (1 - u) + u := by
    intro u hu hu1
    have hmono : StrictMonoOn (fun x : ℝ => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2) (Set.Ico 0 1) := by
      have hderiv : ∀ x : ℝ, x < 1 → HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2)
          (-Real.log (1 - x) - x) x := by
        intro x hx
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id' x).const_sub 1
        have hx1 : (1 - x) ≠ 0 := by linarith
        have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x := by
          have := h1.log hx1
          simpa using this
        have h3 := h1.mul h2
        have h4 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := by
          have := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2))
          exact this.congr_deriv (by simp)
        have h5 := (h3.add h4)
        have e : (fun x : ℝ => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2)
            = (fun x : ℝ => (1 - x) * Real.log (1 - x) + (x - x ^ 2 / 2)) := by funext x; ring
        rw [e]
        exact h5.congr_deriv (by field_simp; ring)
      apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      · intro x hx
        have hx1 : x < 1 := hx.2
        refine ContinuousAt.continuousWithinAt ?_
        exact (hderiv x hx1).continuousAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hderiv x hx.2).deriv]
        have := Real.log_lt_sub_one_of_pos (show 0 < 1 - x by linarith [hx.2]) (by linarith [hx.1])
        linarith
    have := hmono (show (0 : ℝ) ∈ Set.Ico 0 1 by simp) (show u ∈ Set.Ico 0 1 from ⟨hu.le, hu1⟩) hu
    simp at this
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hXi : ∀ k, Integrable (X k) P := fun k =>
    Integrable.of_bound (hX_meas k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hX k ω).1, (hX k ω).2])
  set q : Fin n → ℝ := fun k => ∫ ω, X k ω ∂P with hq
  have hq0 : ∀ k, 0 ≤ q k := fun k => integral_nonneg (fun ω => (hX k ω).1)
  set a : ℝ := ∑ k, q k with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun k _ => hq0 k)
  have hmeanS : ∫ ω', (∑ k, X k ω') / n ∂P = a / n := by
    rw [integral_div, integral_finset_sum _ (fun k _ => hXi k)]
  rw [hmeanS]
  have hnonneg : ∀ ω, 0 ≤ (∑ k, X k ω) / n := fun ω =>
    div_nonneg (Finset.sum_nonneg (fun k _ => (hX k ω).1)) hnR.le
  rcases ha0.eq_or_lt with ha_zero | ha_pos
  · -- a = 0
    rw [← ha_zero]
    have hE : {ω | (∑ k, X k ω) / n < (1 - ε) * (0 / n)} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      simp only [zero_div, mul_zero]; exact hnonneg ω
    rw [hE]
    simp
  · rcases le_or_gt 1 ε with hε1 | hε1
    · have hE : {ω | (∑ k, X k ω) / n < (1 - ε) * (a / n)} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have : (1 - ε) * (a / n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith [hnonneg ω]
      rw [hE]
      simp
      exact Real.exp_pos _
    · -- 0 < ε < 1, a > 0
      have h1ε : 0 < 1 - ε := by linarith
      set s : ℝ := -Real.log (1 - ε) with hs
      have hs0 : 0 ≤ s := by
        have := Real.log_nonpos h1ε.le (by linarith)
        simp only [hs]; linarith
      have hes : Real.exp (-s) = 1 - ε := by simp only [hs, neg_neg]; exact Real.exp_log h1ε
      have hmgfi : ∀ k, mgf (X k) P (-s) ≤ Real.exp (-(q k) * (1 - Real.exp (-s))) := by
        intro k
        have hpt : ∀ ω, Real.exp ((-s) * X k ω) ≤ 1 - X k ω * (1 - Real.exp (-s)) := by
          intro ω
          have hx0 := (hX k ω).1
          have hx1 := (hX k ω).2
          have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-s)) (show 0 ≤ 1 - X k ω by linarith) hx0
            (by ring : (1 - X k ω) + X k ω = 1)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at this
          have e : X k ω * (-s) = (-s) * X k ω := by ring
          rw [e] at this
          linarith
        have hint : Integrable (fun ω => Real.exp ((-s) * X k ω)) P := by
          refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
          · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
              (hX_meas k).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
            nlinarith [(hX k ω).1]
        have hle : ∫ ω, Real.exp ((-s) * X k ω) ∂P ≤ ∫ ω, (1 - X k ω * (1 - Real.exp (-s))) ∂P :=
          integral_mono hint ((integrable_const _).sub ((hXi k).mul_const _)) hpt
        have hval : ∫ ω, (1 - X k ω * (1 - Real.exp (-s))) ∂P = 1 - q k * (1 - Real.exp (-s)) := by
          rw [integral_sub (integrable_const _) ((hXi k).mul_const _), integral_const, integral_mul_const]
          simp [hq]
        unfold mgf
        refine hle.trans ?_
        rw [hval]
        have := Real.add_one_le_exp (-(q k) * (1 - Real.exp (-s)))
        linarith
      have hmg : mgf (fun ω => ∑ k, X k ω) P (-s) ≤ Real.exp (-a * (1 - Real.exp (-s))) := by
        have e : (fun ω => ∑ k, X k ω) = ∑ k, X k := by funext ω; simp
        rw [e, hX_indep.mgf_sum hX_meas Finset.univ]
        calc ∏ k, mgf (X k) P (-s) ≤ ∏ k, Real.exp (-(q k) * (1 - Real.exp (-s))) :=
              Finset.prod_le_prod (fun k _ => mgf_nonneg) (fun k _ => hmgfi k)
          _ = Real.exp (-a * (1 - Real.exp (-s))) := by
              rw [← Real.exp_sum, ha, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
      have hint : Integrable (fun ω => Real.exp ((-s) * ∑ k, X k ω)) P := by
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
        · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
            (Finset.aestronglyMeasurable_fun_sum _ (fun k _ => (hX_meas k).aestronglyMeasurable))
        · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          have : 0 ≤ ∑ k, X k ω := Finset.sum_nonneg (fun k _ => (hX k ω).1)
          nlinarith
      have hch := measure_le_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ k, X k ω) ((1 - ε) * a)
        (t := -s) (by linarith) hint
      have hsub : {ω | (∑ k, X k ω) / n < (1 - ε) * (a / n)} ⊆ {ω | ∑ k, X k ω ≤ (1 - ε) * a} := by
        intro ω hω
        have hω' : (∑ k, X k ω) / n < (1 - ε) * (a / n) := hω
        rw [div_lt_iff₀ hnR] at hω'
        show ∑ k, X k ω ≤ (1 - ε) * a
        have : (1 - ε) * (a / n) * n = (1 - ε) * a := by field_simp
        linarith
      have hstrict := calcLs ε hε hε1
      calc P.real {ω | (∑ k, X k ω) / n < (1 - ε) * (a / n)}
          ≤ P.real {ω | ∑ k, X k ω ≤ (1 - ε) * a} := MeasureTheory.measureReal_mono hsub
        _ ≤ Real.exp (-(-s) * ((1 - ε) * a)) * mgf (fun ω => ∑ k, X k ω) P (-s) := hch
        _ ≤ Real.exp (-(-s) * ((1 - ε) * a)) * Real.exp (-a * (1 - Real.exp (-s))) :=
            mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
        _ = Real.exp (-(-s) * ((1 - ε) * a) + -a * (1 - Real.exp (-s))) := by rw [← Real.exp_add]
        _ < Real.exp (-(ε ^ 2 * n * (a / n)) / 2) := by
            apply Real.exp_lt_exp.2
            rw [hes]
            have e : -(ε ^ 2 * n * (a / n)) / 2 = -(ε ^ 2 * a / 2) := by field_simp
            have e1 : -(-s) * ((1 - ε) * a) + -a * (1 - (1 - ε)) = -(a * ((1 - ε) * Real.log (1 - ε) + ε)) := by
              rw [hs]; ring
            rw [e, e1]
            have := mul_lt_mul_of_pos_left hstrict ha_pos
            linarith


end MultiplayerNoCollision

