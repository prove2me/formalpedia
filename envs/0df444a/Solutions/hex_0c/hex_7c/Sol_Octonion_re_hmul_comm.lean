-- Prove2me | solution 1 for Octonion.re_hmul_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:43:57.085803+00:00
-- url     : https://prove2.me/submissions/56578362-7d82-4ad7-a67a-a47bf6b3d5f8

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Theorems.hex_6d.hex_48.Thm_Octonion_re_mul_comm

set_option autoImplicit true
open Octonion
namespace Octonion
theorem _root_.solution (x y : Octonion) : re (x * y) = re (y * x) := re_mul_comm x y
end Octonion
