-- Prove2me | solution 2 for DeGiorgi.smoothFunToLp_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:37.509814+00:00
-- url     : https://prove2.me/submissions/1fe24ae6-3a2c-49a3-bdf4-07a626817774

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
theorem solution
    {Ω : Set E} (hΩ : IsOpen Ω) :
    smoothFunToLp hΩ IsSmoothTestOn.zero = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
