-- Prove2me | solution 1 for DeGiorgi.norm_fderiv_inversion_le_one_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:06:08.006759+00:00
-- url     : https://prove2.me/submissions/81db8bd5-8ed8-4376-a6b0-0c648aa51bc5

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_36.hex_83.Thm_DeGiorgi_norm_fderiv_inversion_zero_one

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖ ≤ 1 := by
  rcases hx with ⟨h1, _h2⟩
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hnorm_ge_one : 1 ≤ ‖x‖ := by linarith
  have hle : (1 / ‖x‖ : ℝ) ≤ 1 := by
    simpa [one_div] using (inv_le_one_of_one_le₀ hnorm_ge_one)
  have hsq : (1 / ‖x‖ : ℝ) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ (1 / ‖x‖ : ℝ) := by positivity
    have hsq' := mul_self_le_mul_self hnn hle
    simpa [sq] using hsq'
  exact (norm_fderiv_inversion_zero_one (d := d) hx0).trans hsq
end DeGiorgi
