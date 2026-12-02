-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereOneBlend_fderiv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:16:19.709241+00:00
-- url     : https://prove2.me/submissions/4c27348a-6c15-4e8a-992b-75d4607665b3

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_2a.hex_c4.Thm_DeGiorgi_myCutoff_fderiv_bound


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
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖ ≤ ↑Mst * (ε + ε)⁻¹ := by
  have hcut :
      ‖fderiv ℝ (myCutoff (0 : E) (1 - ε) (1 + ε)) x‖ ≤ ↑Mst * ((1 + ε) - (1 - ε))⁻¹ :=
    myCutoff_fderiv_bound (d := d) (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) (by linarith) x
  have hEq :
      fderiv ℝ (sphereOneBlend (d := d) ε) x =
        -(fderiv ℝ (myCutoff (0 : E) (1 - ε) (1 + ε)) x) := by
    unfold sphereOneBlend
    exact fderiv_const_sub (𝕜 := ℝ) (f := myCutoff (0 : E) (1 - ε) (1 + ε)) (c := (1 : ℝ)) (x := x)
  calc
    ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖
        = ‖fderiv ℝ (myCutoff (0 : E) (1 - ε) (1 + ε)) x‖ := by
            rw [hEq, norm_neg]
  _ ≤ ↑Mst * ((1 + ε) - (1 - ε))⁻¹ := hcut
  _ = ↑Mst * (ε + ε)⁻¹ := by ring_nf
end DeGiorgi.SmoothApproximationInternal
