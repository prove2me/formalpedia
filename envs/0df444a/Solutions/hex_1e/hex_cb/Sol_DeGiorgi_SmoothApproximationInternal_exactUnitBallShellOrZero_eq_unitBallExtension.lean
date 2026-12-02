-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exactUnitBallShellOrZero_eq_unitBallExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:02.082993+00:00
-- url     : https://prove2.me/submissions/0fec023c-e3da-48d6-a993-ec5b29708d38

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_84.hex_8b.Thm_DeGiorgi_unitBallExtension_eq_shellFormula_of_mem_outerShell
import Theorems.hex_fc.hex_87.Thm_DeGiorgi_unitBallExtension_eq_zero_of_two_le_norm


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} {x : E} (hx : x ∉ Metric.closedBall (0 : E) 1) :
    exactUnitBallShellOrZero (d := d) ψ x = unitBallExtension (d := d) ψ x := by
  classical
  by_cases hOuter : x ∈ unitBallOuterShell (d := d)
  · unfold exactUnitBallShellOrZero
    simp [hOuter, unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hOuter]
  · unfold exactUnitBallShellOrZero
    simp [hOuter]
    have hgt1 : 1 < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      linarith
    have hnorm : 2 ≤ ‖x‖ := by
      by_cases hlt2 : ‖x‖ < 2
      · exact False.elim (hOuter ⟨hgt1, hlt2⟩)
      · exact le_of_not_gt hlt2
    simpa using (unitBallExtension_eq_zero_of_two_le_norm (d := d) (u := ψ) hnorm).symm
end DeGiorgi.SmoothApproximationInternal
