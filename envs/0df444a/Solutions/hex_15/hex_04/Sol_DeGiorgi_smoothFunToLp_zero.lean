-- Prove2me | solution 1 for DeGiorgi.smoothFunToLp_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:58:13.598355+00:00
-- url     : https://prove2.me/submissions/aacdbfb0-93ff-494f-8797-12e8d2e01dfc

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) :
    smoothFunToLp hΩ IsSmoothTestOn.zero = 0 := by
  let _ := (inferInstance : NeZero d)
  let hu0 := smoothTestWitness hΩ IsSmoothTestOn.zero
  let hu0Lp := hu0.memLp
  change hu0Lp.toLp (0 : E → ℝ) = 0
  exact hu0Lp.toLp_zero
end DeGiorgi
