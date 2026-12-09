-- Prove2me | solution 1 for Noba2021.Bridges.zeroBarrierGeneratorAnchor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:14:08.782809+00:00
-- url     : https://prove2.me/submissions/90861432-b2e8-4b6c-aaf1-bf5752b9e436

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (g : ℝ → ℝ) (q : ℝ) (hq : 0<q)
    (hY : ∀ᵐ ω ∂P, ∀ t≥0,Y t ω=0)
    (hOcc : (∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-q*t)*g (Y t ω) ∂(volume : Measure ℝ) ∂P)=0) :
    g 0=0 := by
  have H (ω : Ω) (ho : ∀ t≥0,Y t ω=0) :
      (∫ t in Ici (0:ℝ),Real.exp (-q*t)*g (Y t ω) ∂(volume : Measure ℝ))=g 0/q := by
    calc
      _ = ∫ t in Ici (0:ℝ),Real.exp (-q*t)*g 0 ∂(volume : Measure ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ici] with t ht
        rw [ho t ht]
      _ = _ := by
        rw [integral_mul_const,integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
        simp only [mul_zero,Real.exp_zero,div_neg,neg_div,neg_neg]
        ring
  have H' := integral_congr_ae (hY.mono H)
  rw [hOcc,integral_const,probReal_univ,one_smul] at H'
  exact (div_eq_zero_iff.mp H'.symm).resolve_right hq.ne'
