-- Prove2me | solution 1 for CVQKD.Discrete.countable_energy
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:11.253402+00:00
-- url     : https://prove2.me/submissions/2f955266-e2ac-4521-a7f4-51de4ed82525

import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator

noncomputable section

/-! Integrability and the sharp constant on the completed spectator space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}

theorem solution {κ A : Type*} [MeasurableSpace A] {μ : Measure A}
    (w : κ → ℝ≥0∞) (hw : ∑' k, w k ≠ ∞) (g : κ → A → ℝ≥0∞)
    (hg : ∀ k, AEMeasurable (g k) μ) (hz : ∀ k, w k = 0 → ∀ z, g k z = 0) :
    (∫⁻ z, ∑' k, g k z ∂μ) = ∑' k, ∫⁻ z, g k z ∂μ := by
  let S := Function.support w
  have : Countable S := (Summable.countable_support_ennreal hw).to_subtype
  have he (z : A) : ∑' k, g k z = ∑' k : S, g k.val z := by
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun k => g k z)
    exact fun k hk h => hk (hz k h z)
  simp_rw [he]
  rw [lintegral_tsum (f := fun k : S => g k.val) (fun k => hg k.val)]
  apply tsum_subtype_eq_of_support_subset (f := fun k => ∫⁻ z, g k z ∂μ)
  intro k hk h
  apply hk
  simp only [hz k h, lintegral_zero]
