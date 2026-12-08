-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_tendsto_top_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:56:50.649733+00:00
-- url     : https://prove2.me/submissions/9b07f11a-041e-455b-b77d-c9d25d1f6250

import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_d5.hex_fd.Thm_BOLDSelect_Balance_assumptions_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hne : μx ≠ μy)
    (hμx : 0 < μx) (hμy : 0 < μy)
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by
  set c := min μx μy / 2 with hc
  set d := max μx μy + 1 with hd
  have hc0 : 0 < c := by rw [hc]; exact half_pos (lt_min hμx hμy)
  have hcd : c ≤ d := by
    have := min_le_max (a := μx) (b := μy)
    have : min μx μy / 2 ≤ min μx μy := half_le_self (le_min hμx.le hμy.le)
    rw [hc, hd]; linarith
  have hA1 := (assumptions_poisson Fam hFam (fun _ => c) (fun _ => d) (fun _ => hc0)
    (fun _ => hcd)).2.1
  have hmem : ∀ μ, 0 < μ → μ ≤ max μx μy → min μx μy ≤ μ → μ ∈ Ioo c d := by
    intro μ hμ h1 h2
    constructor
    · rw [hc]; linarith [half_lt_self (lt_min hμx hμy)]
    · rw [hd]; linarith
  exact gammaRate_tendsto_top Fam (fun _ => c) (fun _ => d) hA1 N θ x y μx μy hne
    (hmem μx hμx (le_max_left _ _) (min_le_left _ _))
    (hmem μy hμy (le_max_right _ _) (min_le_right _ _)) hNx hNy hθx hθy


