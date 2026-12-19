-- Prove2me | solution 1 for CVQKD.Discrete.lift_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:35.29872+00:00
-- url     : https://prove2.me/submissions/9d2ec283-c20e-4267-85e0-f1d382470d47

import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution

noncomputable section

/-! Spectator extension of the optical row inequality. Finite partial sums over
an arbitrary Hilbert basis avoid a separability assumption on the spectator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    (p : I → ℝ≥0∞) (u : I → E) (w : X → ℝ≥0∞) (v : X → E) (c : ℝ≥0∞)
    (hmeas : ∀ e : E, Measurable fun x => w x * mass (inner ℂ e (v x)))
    (hle : ∀ e : E, ∑ i, p i * mass (inner ℂ e (u i)) ≤
      c * ∫⁻ x, w x * mass (inner ℂ e (v x)) ∂μ) :
    ∑ i, p i * mass (u i) ≤ c * ∫⁻ x, w x * mass (v x) ∂μ := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  have hp (z : E) : mass z = ∑' k, mass (inner ℂ (b k) z) :=
    hilbertBasis_norm_sq_ofReal b z
  calc
    _ = ∑' k, ∑ i, p i * mass (inner ℂ (b k) (u i)) := by
      have hp' (i : I) := hp (u i)
      simp_rw [hp', ← ENNReal.tsum_mul_left]
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun i k => p i * mass (inner ℂ (b k) (u i))))
    _ ≤ ∑' k, c * ∫⁻ x, w x * mass (inner ℂ (b k) (v x)) ∂μ :=
      ENNReal.tsum_le_tsum (fun k => hle (b k))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul_right
      apply ENNReal.summable.tsum_le_of_sum_le
      intro t
      rw [← lintegral_finsetSum t (fun k _ => hmeas (b k))]
      apply lintegral_mono
      intro x
      dsimp only
      rw [← Finset.mul_sum, hp (v x)]
      exact mul_le_mul_right (ENNReal.sum_le_tsum _) _
