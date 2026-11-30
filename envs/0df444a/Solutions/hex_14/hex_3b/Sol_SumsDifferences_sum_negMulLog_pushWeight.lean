-- Prove2me | solution 1 for SumsDifferences.sum_negMulLog_pushWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:22:52.214645+00:00
-- url     : https://prove2.me/submissions/b8f3b19d-1b8f-4cd2-898f-05e935eeb6dd

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq δ] (s : Finset ι) (p : ι → ℝ) (φ : ι → δ) :
    ∑ i ∈ s, -(p i * Real.log (pushWeight s p φ (φ i))) = pushEntropy s p φ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := s.image φ)
      (fun i hi => Finset.mem_image_of_mem _ hi)
      (fun i => -(p i * Real.log (pushWeight s p φ (φ i))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : ∀ i ∈ s.filter (fun i => φ i = a),
      -(p i * Real.log (pushWeight s p φ (φ i))) = -(p i * Real.log (pushWeight s p φ a)) := by
    intro i hi; rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hc]
  have hfac : ∑ i ∈ s.filter (fun i => φ i = a), -(p i * Real.log (pushWeight s p φ a))
      = -((∑ i ∈ s.filter (fun i => φ i = a), p i) * Real.log (pushWeight s p φ a)) := by
    rw [Finset.sum_mul]; simp
  rw [hfac]
  simp [Real.negMulLog, pushWeight]
end SumsDifferences
