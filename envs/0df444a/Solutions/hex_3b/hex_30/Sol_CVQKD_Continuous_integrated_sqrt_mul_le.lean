-- Prove2me | solution 1 for CVQKD.Continuous.integrated_sqrt_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:53.288317+00:00
-- url     : https://prove2.me/submissions/82e8bed1-6dfe-4615-bb5b-0ca7fc58f187

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

section
open MeasureTheory Filter
open scoped ENNReal
namespace CVQKD.Continuous

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Nonnegative integrable local masses have square roots in `L²`, even when the
local masses exceed one and the underlying measure has infinite total mass. -/
private theorem sqrt_memLp_two {m : Y → ℝ} (hm : Integrable m ν)
    (hm0 : 0 ≤ᵐ[ν] m) : MemLp (fun y => Real.sqrt (m y)) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun y => Real.sqrt (m y)) ν :=
    hm.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hmeas).2
  apply hm.congr
  filter_upwards [hm0] with y hy
  exact (Real.sq_sqrt hy).symm
end CVQKD.Continuous
end

open MeasureTheory Filter
open scoped ENNReal
open CVQKD
open CVQKD.Continuous
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem solution {m e : Y → ℝ}
    (hm : Integrable m ν) (he : Integrable e ν)
    (hm0 : 0 ≤ᵐ[ν] m) (he0 : 0 ≤ᵐ[ν] e) :
    Integrable (fun y => Real.sqrt (m y * e y)) ν ∧
      (∫ y, Real.sqrt (m y * e y) ∂ν) ≤
        Real.sqrt (∫ y, m y ∂ν) * Real.sqrt (∫ y, e y ∂ν) := by
  have hm2 := sqrt_memLp_two hm hm0
  have he2 := sqrt_memLp_two he he0
  have heq : (fun y => Real.sqrt (m y * e y)) =ᵐ[ν]
      (fun y => Real.sqrt (m y) * Real.sqrt (e y)) := by
    filter_upwards [hm0] with y hy
    exact Real.sqrt_mul hy (e y)
  constructor
  · exact (hm2.integrable_mul he2).congr heq.symm
  · rw [integral_congr_ae heq]
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall (fun y => Real.sqrt_nonneg (m y)))
      (Eventually.of_forall (fun y => Real.sqrt_nonneg (e y)))
      (by simpa using hm2) (by simpa using he2)
    have hmpow : (∫ y, Real.sqrt (m y) ^ (2 : ℝ) ∂ν) = ∫ y, m y ∂ν := by
      apply integral_congr_ae
      filter_upwards [hm0] with y hy
      rw [Real.rpow_two, Real.sq_sqrt hy]
    have hepow : (∫ y, Real.sqrt (e y) ^ (2 : ℝ) ∂ν) = ∫ y, e y ∂ν := by
      apply integral_congr_ae
      filter_upwards [he0] with y hy
      rw [Real.rpow_two, Real.sq_sqrt hy]
    simpa only [hmpow, hepow, ← Real.sqrt_eq_rpow] using hcs
