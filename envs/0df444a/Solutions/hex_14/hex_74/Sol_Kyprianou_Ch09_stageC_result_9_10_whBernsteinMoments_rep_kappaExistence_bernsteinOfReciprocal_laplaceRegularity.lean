-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_laplaceRegularity
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T08:18:16.606929+00:00
-- url     : https://prove2.me/submissions/d3542bc1-5f79-4792-9770-e70f9b3de647

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      (∀ θ : ℝ, 0 ≤ θ → 0 < (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) ∧
        (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) ≤ 1) ∧
      (∀ θ : ℝ, 0 < θ → HasDerivAt
        (fun t : ℝ => ∫ pair, Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν))
        (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) * -(Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν))
        θ) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨hMeas, hnn, hprob, hIio⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨gY, hgYmeas, hgg⟩ := hMeas
  have hgYnn : ∀ᵐ p ∂(P.prod ν), 0 ≤ gY p := by
    filter_upwards [hnn, hgg] with p hp hpp
    rw [← hpp]
    exact hp
  have hexpint : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun p => Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p)) (P.prod ν) := by
    intro t ht
    have h1 : Integrable (fun p => Real.exp (-t * gY p)) (P.prod ν) := by
      apply MeasureTheory.Integrable.of_bound (C := 1)
        ((hgYmeas.const_mul (-t)).exp.stronglyMeasurable.aestronglyMeasurable)
      filter_upwards [hgYnn] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have e1 : -t * gY p = -(t * gY p) := by ring
      rw [e1]
      exact neg_nonpos.mpr (mul_nonneg ht hp)
    apply h1.congr
    filter_upwards [hgg] with p hpp
    rw [hpp]
  have hexpmeas : ∀ t : ℝ,
      AEStronglyMeasurable (fun p => Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p)) (P.prod ν) := by
    intro t
    have hsm : AEStronglyMeasurable (fun p => Real.exp (-t * gY p)) (P.prod ν) :=
      (hgYmeas.const_mul (-t)).exp.stronglyMeasurable.aestronglyMeasurable
    have heq : (fun p => Real.exp (-t * gY p)) =ᵐ[P.prod ν]
        (fun p => Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p)) := by
      filter_upwards [hgg] with p hpp
      rw [hpp]
    exact hsm.congr heq
  have hkey : ∀ y a : ℝ, 0 ≤ y → 0 < a → y * Real.exp (-(a * y)) ≤ 1 / a := by
    intro y a hy ha
    have hexp : (0 : ℝ) < Real.exp (a * y) := Real.exp_pos _
    have h1 : a * y ≤ Real.exp (a * y) := by
      have h := Real.add_one_le_exp (a * y)
      linarith
    have h2 : y ≤ Real.exp (a * y) / a := by
      rw [le_div_iff₀ ha]
      calc y * a = a * y := by ring
        _ ≤ Real.exp (a * y) := h1
    calc y * Real.exp (-(a * y)) = y / Real.exp (a * y) := by
            rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ 1 / a := by
          rw [div_le_iff₀ hexp, mul_comm (1 / a) _, mul_one_div]
          exact h2
  have hderiv : ∀ c t : ℝ,
      HasDerivAt (fun t => Real.exp (-t * c)) (Real.exp (-t * c) * -c) t := by
    intro c t
    have h1 : HasDerivAt (fun t => -t * c) (-c) t := by
      have h := (hasDerivAt_id t).neg.mul_const c
      simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul] using h
    exact h1.exp
  constructor
  · intro θ hθ
    have hle : (∫ p, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p) ∂(P.prod ν)) ≤ 1 := by
      have hae : (fun p => Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p)) ≤ᵐ[P.prod ν]
          (fun _ => (1 : ℝ)) := by
        filter_upwards [hnn] with p hp
        show Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p) ≤ 1
        rw [Real.exp_le_one_iff]
        have e1 : -θ * Kyprianou.Ch09.B1.expMaximum X e p
            = -(θ * Kyprianou.Ch09.B1.expMaximum X e p) := by ring
        rw [e1]
        exact neg_nonpos.mpr (mul_nonneg hθ hp)
      have h := MeasureTheory.integral_mono_ae (hexpint θ hθ)
        (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) (P.prod ν)) hae
      simpa using h
    have hpos : 0 < ∫ p, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p) ∂(P.prod ν) :=
      MeasureTheory.integral_exp_pos (hexpint θ hθ)
    exact ⟨hpos, hle⟩
  · intro θ hθ
    have hF_meas : ∀ᶠ t in nhds θ,
        AEStronglyMeasurable (fun p => Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p)) (P.prod ν) :=
      Filter.Eventually.of_forall fun t => hexpmeas t
    have hF'_meas : AEStronglyMeasurable
        (fun p => Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p) * -(Kyprianou.Ch09.B1.expMaximum X e p)) (P.prod ν) := by
      have hsm : AEStronglyMeasurable (fun p => Real.exp (-θ * gY p) * -(gY p)) (P.prod ν) :=
        ((hgYmeas.const_mul (-θ)).exp.mul hgYmeas.neg).stronglyMeasurable.aestronglyMeasurable
      have heq : (fun p => Real.exp (-θ * gY p) * -(gY p)) =ᵐ[P.prod ν]
          (fun p => Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p) * -(Kyprianou.Ch09.B1.expMaximum X e p)) := by
        filter_upwards [hgg] with p hpp
        rw [hpp]
      exact hsm.congr heq
    have h_bound : ∀ᵐ p ∂(P.prod ν), ∀ t ∈ Set.Ioi (θ / 2),
        ‖Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p) * -(Kyprianou.Ch09.B1.expMaximum X e p)‖
          ≤ (fun _ => 2 / θ) p := by
      filter_upwards [hnn] with p hp t ht
      have ht' : θ / 2 < t := ht
      have hnorm : ‖Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p) * -(Kyprianou.Ch09.B1.expMaximum X e p)‖
          = Kyprianou.Ch09.B1.expMaximum X e p * Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p) := by
        rw [Real.norm_eq_abs,
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hp))]
        ring
      rw [hnorm]
      have hle1 : -t * Kyprianou.Ch09.B1.expMaximum X e p
          ≤ -(θ / 2) * Kyprianou.Ch09.B1.expMaximum X e p := by
        have h := mul_le_mul_of_nonneg_right ht'.le hp
        linarith
      have hstep : Kyprianou.Ch09.B1.expMaximum X e p * Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p)
          ≤ Kyprianou.Ch09.B1.expMaximum X e p * Real.exp (-(θ / 2) * Kyprianou.Ch09.B1.expMaximum X e p) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle1) hp
      refine le_trans hstep ?_
      have hk := hkey (Kyprianou.Ch09.B1.expMaximum X e p) (θ / 2) hp (by linarith)
      rwa [one_div, inv_div, ← neg_mul] at hk
    have h_diff : ∀ᵐ p ∂(P.prod ν), ∀ t ∈ Set.Ioi (θ / 2),
        HasDerivAt (fun t => Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p))
          (Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p) * -(Kyprianou.Ch09.B1.expMaximum X e p)) t :=
      Filter.Eventually.of_forall fun p t _ => hderiv _ t
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := P.prod ν)
      (F := fun t p => Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p))
      (F' := fun t p => Real.exp (-t * Kyprianou.Ch09.B1.expMaximum X e p) * -(Kyprianou.Ch09.B1.expMaximum X e p))
      (s := Set.Ioi (θ / 2)) (bound := fun _ => 2 / θ)
      (Ioi_mem_nhds (by linarith : θ / 2 < θ)) hF_meas (hexpint θ hθ.le) hF'_meas
      h_bound (integrable_const _) h_diff).2
    exact hmain
