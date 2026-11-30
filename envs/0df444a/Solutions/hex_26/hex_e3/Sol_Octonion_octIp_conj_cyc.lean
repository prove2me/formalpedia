-- Prove2me | solution 1 for Octonion.octIp_conj_cyc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:01:06.46544+00:00
-- url     : https://prove2.me/submissions/5d24554b-4b52-44cc-a414-5aea591aa817

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
import Theorems.hex_9b.hex_9e.Thm_Octonion_octIp_eq_re
import Theorems.hex_a0.hex_03.Thm_Octonion_re_three_cyc

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (a b c : Octonion) :
    octIp (mul (conj a) (conj b)) c = octIp (mul (conj b) (conj c)) a := by
  rw [octIp_eq_re, octIp_eq_re]
  exact re_three_cyc (conj a) (conj b) (conj c)
end Octonion
