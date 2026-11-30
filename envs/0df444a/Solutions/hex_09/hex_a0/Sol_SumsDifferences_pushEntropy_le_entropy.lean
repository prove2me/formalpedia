-- Prove2me | solution 1 for SumsDifferences.pushEntropy_le_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:34.753911+00:00
-- url     : https://prove2.me/submissions/cbc88679-89c9-4e44-8ce5-22d314464167

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {t : Finset ι} {ν : ι → ℝ} (hν : ∀ i ∈ t, 0 ≤ ν i) (ψ : ι → α) :
    pushEntropy t ν ψ ≤ entropy t ν := by
  classical
  have key : ∀ a ∈ t.image ψ, Real.negMulLog (pushWeight t ν ψ a)
      ≤ ∑ i ∈ t with ψ i = a, Real.negMulLog (ν i) := by
    intro a _
    set F := t.filter (fun i => ψ i = a) with hF
    have hsub : F ⊆ t := Finset.filter_subset _ _
    have hnn : ∀ i ∈ F, 0 ≤ ν i := fun i hi => hν i (hsub hi)
    have hle : ∀ i ∈ F, ν i ≤ ∑ j ∈ F, ν j := fun i hi => Finset.single_le_sum hnn hi
    have hstep : ∀ i ∈ F, -(ν i * Real.log (∑ j ∈ F, ν j)) ≤ Real.negMulLog (ν i) := by
      intro i hi
      rcases eq_or_lt_of_le (hnn i hi) with h | h
      · simp [Real.negMulLog, ← h]
      · have hlog : Real.log (ν i) ≤ Real.log (∑ j ∈ F, ν j) := Real.log_le_log h (hle i hi)
        simp only [Real.negMulLog]
        nlinarith
    calc Real.negMulLog (pushWeight t ν ψ a)
        = -((∑ i ∈ F, ν i) * Real.log (∑ j ∈ F, ν j)) := by
          simp [pushWeight, Real.negMulLog, hF]
      _ = ∑ i ∈ F, -(ν i * Real.log (∑ j ∈ F, ν j)) := by rw [Finset.sum_mul]; simp
      _ ≤ ∑ i ∈ F, Real.negMulLog (ν i) := Finset.sum_le_sum hstep
  calc pushEntropy t ν ψ = ∑ a ∈ t.image ψ, Real.negMulLog (pushWeight t ν ψ a) := rfl
    _ ≤ ∑ a ∈ t.image ψ, ∑ i ∈ t with ψ i = a, Real.negMulLog (ν i) := Finset.sum_le_sum key
    _ = entropy t ν :=
        Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem ψ hi) _
end SumsDifferences
