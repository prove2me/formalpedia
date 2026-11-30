-- Prove2me | solution 1 for P2M_Octonion_octIp_conj_cyc__d83874f43ec4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:16:40.47721+00:00
-- url     : https://prove2.me/submissions/b7b4d6b7-88c2-47d9-b461-800831cfe332

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
import Theorems.hex_26.hex_e3.Thm_Octonion_octIp_conj_cyc

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (a b c : Octonion) :
    octIp (mul (conj a) (conj b)) c = octIp (mul (conj c) (conj a)) b := by
  rw [octIp_conj_cyc, octIp_conj_cyc]
end Octonion
