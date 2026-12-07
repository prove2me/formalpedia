-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.restricted_joint_compensator_implies_scalar_renewal_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:49:06.017965+00:00
-- url     : https://prove2.me/submissions/781e80a3-f730-44e2-a31b-610b9ca9108c

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (hH : Measurable H)
    (A : Set Ω) (a b ψ : ℝ) (hab : a ≤ b)
    (hJ : Integrable H ((volume.restrict (Ioc a b)).prod (P.restrict A)))
    (ha : Integrable (fun w => H (a,w)) (P.restrict A))
    (hb : Integrable (fun w => H (b,w)) (P.restrict A))
    (hm : (∫ w in A, H (b,w) - ψ * (∫ s in a..b, H (s,w)) ∂P) =
      ∫ w in A, H (a,w) ∂P) :
    (∫ w in A, H (b,w) ∂P) - (∫ w in A, H (a,w) ∂P) =
      ψ * ∫ s in a..b, (∫ w in A, H (s,w) ∂P) := by
  let I := volume.restrict (Ioc a b)
  let Q := P.restrict A
  haveI : IsFiniteMeasure I := ⟨by
    simpa [I] using (measure_Ioc_lt_top (μ := volume) (a := a) (b := b))⟩
  have hJI : Integrable (fun w => ∫ s in a..b, H (s,w)) Q := by
    simpa only [intervalIntegral.integral_of_le hab] using
      (hJ.integral_prod_right (μ := I) (ν := Q))
  have hf :
      (∫ w in A, (∫ s in a..b, H (s,w)) ∂P) =
        ∫ s in a..b, ∫ w in A, H (s,w) ∂P := by
    simp only [intervalIntegral.integral_of_le hab]
    exact (integral_integral_swap (μ := I) (ν := Q) (f := fun s w => H (s,w)) hJ).symm
  rw [integral_sub hb (hJI.const_mul ψ),integral_const_mul,hf] at hm
  linarith
