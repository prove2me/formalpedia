-- Prove2me | solution 1 for NullConeGravity.finite_dimension_from_independent_cap_recovery
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:12:47.355171+00:00
-- url     : https://prove2.me/submissions/b977ec6b-7133-4dd2-b139-9b3d0c755da7

import Theorems.hex_05.hex_ba.Thm_NullConeCut_finite_dimensional_of_closed_sewing
import Theorems.hex_1d.hex_50.Thm_NullConeCap_signed_cycle_limit_of_independent_cap_recovery
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Filter
open scoped InnerProductSpace Topology BigOperators

theorem solution {E R ι Cycle H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nonempty Cycle] [DecidableEq ι] {F : Filter R} [F.NeBot]
    (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (support : R → Finset ι)
    (direct : R → H) (regulated : R → ι → H) (ψ : H) (column : ι → H)
    (X : H →L[ℂ] H)
    (orthogonal : ∀ i j, i ≠ j → ⟪column i, column j⟫_ℂ = 0)
    (direct_limit : Tendsto direct F (𝓝 ψ))
    (column_limit : ∀ i, Tendsto (fun r => regulated r i) F (𝓝 (column i)))
    (zero_outside : ∀ r i, i ∉ support r → regulated r i = 0)
    (mixed_defect : ∀ i, Tendsto (fun r =>
      ⟪regulated r i, direct r⟫_ℂ - ⟪regulated r i, regulated r i⟫_ℂ) F (𝓝 0))
    (mass_defect : Tendsto (fun r =>
      ‖direct r‖ ^ 2 - ∑ i ∈ support r, ‖regulated r i‖ ^ 2) F (𝓝 0))
    (uniform_tail : ∀ ε : ℝ, 0 < ε → ∃ P : Finset Cycle,
      ∀ᶠ r in F, ∑ i ∈ (support r \ cut P), ‖regulated r i‖ ^ 2 ≤ ε)
    (weight mean : Finset Cycle → ℝ) (δ : ℝ)
    (positive_uncut : 0 < (⟪ψ, X ψ⟫_ℂ).re)
    (weights : ∀ P, P.Nonempty → 0 ≤ weight P)
    (cut_estimate : ¬ FiniteDimensional ℂ E → ∀ P, P.Nonempty → mean P ≤ δ / 2)
    (identify_cut : ∀ P, weight P * (mean P - δ / 2) =
      (⟪(∑ i ∈ cut P, column i), X (∑ i ∈ cut P, column i)⟫_ℂ).re) :
    FiniteDimensional ℂ E := by
  have recovered := NullConeCap.signed_cycle_limit_of_independent_cap_recovery owner cut members
    support direct regulated ψ column X orthogonal direct_limit column_limit zero_outside
    mixed_defect mass_defect uniform_tail
  apply NullConeCut.finite_dimensional_of_closed_sewing weight mean δ _ positive_uncut weights cut_estimate
  simpa only [identify_cut] using recovered.2
