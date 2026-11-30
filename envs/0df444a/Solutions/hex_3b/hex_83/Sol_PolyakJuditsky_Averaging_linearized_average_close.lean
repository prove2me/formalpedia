-- Prove2me | solution 1 for PolyakJuditsky.Averaging.linearized_average_close
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:15:20.902372+00:00
-- url     : https://prove2.me/submissions/32c3b50c-5f22-4a9a-bc92-af06c19cb19b

import Theorems.hex_6b.hex_3d.Thm_PolyakJuditsky_Averaging_iterate_tendsto_ae
import Theorems.hex_55.hex_ad.Thm_PolyakJuditsky_Averaging_error_power_summable
import Theorems.hex_82.hex_9a.Thm_PolyakJuditsky_Averaging_linearization_error_average
open MeasureTheory ProbabilityTheory Filter Topology
open PolyakJuditsky.Averaging in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (G S : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hR : Continuous R) (h31 : LyapunovAssumption R xstar V)
    (h32 : LinearizationAssumption R xstar G lam)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S) (h34 : StepAssumption γ lam) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ => Real.sqrt t • (saAverage (x₀ - xstar) γ (matApply G) ξ t ω
        - (saAverage x₀ γ R ξ t ω - xstar))) atTop (𝓝 0) := by
  have hconv := iterate_tendsto_ae P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
  have hsum := error_power_summable P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
  have hγ4 : StepCondition4 γ := ⟨h34.1, h34.2.2.2.1, h34.2.1⟩
  filter_upwards [hconv, hsum] with ω h1 h2
  exact linearization_error_average x₀ xstar γ R (fun s => ξ s ω) G lam h32.2.2.2 hγ4 h32.2.2.1 h1 h2
