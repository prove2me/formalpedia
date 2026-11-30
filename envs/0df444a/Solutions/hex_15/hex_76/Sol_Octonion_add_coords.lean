-- Prove2me | solution 1 for Octonion.add_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:27.138127+00:00
-- url     : https://prove2.me/submissions/a599306e-92f8-42c8-9261-7d49c0bf7aee

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (a b : Octonion) (i : Fin 8) : (a + b).coords i = a.coords i + b.coords i := rfl
end Octonion
