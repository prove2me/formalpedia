-- Prove2me | solution 1 for Auto.aux_memLp_two_of_integrable_product_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:20.740349+00:00
-- url     : https://prove2.me/submissions/60360505-5cd8-4a46-a51c-480fc463aca5

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (a : P → ℝ → ℝ)
    (ha : AEStronglyMeasurable (fun p => ∫ r : ℝ, a p r) μ)
    (hH : Integrable (fun q : P × (ℝ × ℝ) =>
      a q.1 q.2.1 * a q.1 q.2.2) (μ.prod volume)) :
    MemLp (fun p => ∫ r : ℝ, a p r) 2 μ := by
  rw [memLp_two_iff_integrable_sq ha]
  have hI := hH.integral_prod_left
  refine hI.congr ?_
  filter_upwards [] with p
  change (∫ q : ℝ × ℝ, a p q.1 * a p q.2) = (∫ r : ℝ, a p r) ^ 2
  rw [show (∫ q : ℝ × ℝ, a p q.1 * a p q.2) =
    (∫ r : ℝ, a p r) * ∫ r : ℝ, a p r by
      simpa only [Measure.volume_eq_prod] using integral_prod_mul (a p) (a p)]
  ring
end Auto
