-- Prove2me | solution 1 for Quaternion.finrank_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:42:46.080827+00:00
-- url     : https://prove2.me/submissions/0bc41024-a775-4eeb-b161-9f35abfec784

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open CompositionAlgebra
open scoped Quaternion
namespace Quaternion
theorem _root_.solution : Module.finrank ℝ ℍ[ℝ] = 4 := Quaternion.finrank_eq_four
end Quaternion
