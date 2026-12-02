-- Prove2me | solution 1 for DeGiorgi.lintegralOn_le_sum_lintegralOn_of_finite_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:34:03.37106+00:00
-- url     : https://prove2.me/submissions/e2800508-bdc5-4447-8c49-041ade558e65

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace DeGiorgi
set_option maxHeartbeats 800000 in
private theorem lintegral_biUnion_finset_le_sum
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (t : Finset ι) (U : ι → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in (⋃ i ∈ t, U i), f x ∂ μ) ≤
      Finset.sum t (fun i => ∫⁻ x in U i, f x ∂ μ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp
  | insert a t ha ih =>
      calc
        (∫⁻ x in (⋃ i ∈ insert a t, U i), f x ∂ μ)
            = ∫⁻ x in (U a ∪ ⋃ i ∈ t, U i), f x ∂ μ := by
                simp
        _ ≤ (∫⁻ x in U a, f x ∂ μ) + ∫⁻ x in (⋃ i ∈ t, U i), f x ∂ μ := by
              exact lintegral_union_le f (U a) (⋃ i ∈ t, U i)
        _ ≤ (∫⁻ x in U a, f x ∂ μ) + Finset.sum t (fun i => ∫⁻ x in U i, f x ∂ μ) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_right ih (∫⁻ x in U a, f x ∂ μ)
        _ = Finset.sum (insert a t) (fun i => ∫⁻ x in U i, f x ∂ μ) := by
              simp [Finset.sum_insert, ha]
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {t : Finset ι}
    {s : Set α} {U : ι → Set α} {f : α → ℝ≥0∞}
    (hcover : s ⊆ ⋃ i ∈ t, U i) :
    (∫⁻ x in s, f x ∂ μ) ≤
      Finset.sum t (fun i => ∫⁻ x in U i, f x ∂ μ) := by
  calc
    (∫⁻ x in s, f x ∂ μ) ≤ (∫⁻ x in (⋃ i ∈ t, U i), f x ∂ μ) := by
      exact lintegral_mono_set hcover
    _ ≤ Finset.sum t (fun i => ∫⁻ x in U i, f x ∂ μ) :=
      lintegral_biUnion_finset_le_sum t U f
end DeGiorgi
