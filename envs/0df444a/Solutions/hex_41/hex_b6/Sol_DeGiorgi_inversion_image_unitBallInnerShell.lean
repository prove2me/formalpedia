-- Prove2me | solution 1 for DeGiorgi.inversion_image_unitBallInnerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:06:06.637886+00:00
-- url     : https://prove2.me/submissions/73633722-2515-4ce9-9cc5-8dad1df2ccd5

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_82.hex_c0.Thm_DeGiorgi_inversion_mem_unitBallInnerShell_of_mem_outerShell
import Theorems.hex_8d.hex_f6.Thm_DeGiorgi_inversion_mem_unitBallOuterShell_of_mem_innerShell

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution :
    EuclideanGeometry.inversion (0 : E) 1 '' unitBallInnerShell (d := d) =
      unitBallOuterShell (d := d) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact inversion_mem_unitBallOuterShell_of_mem_innerShell (d := d) hx
  · intro hy
    refine ⟨EuclideanGeometry.inversion (0 : E) 1 y, ?_, ?_⟩
    · exact inversion_mem_unitBallInnerShell_of_mem_outerShell (d := d) hy
    · exact EuclideanGeometry.inversion_inversion (c := (0 : E)) (R := (1 : ℝ)) one_ne_zero y
end DeGiorgi
