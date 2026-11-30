-- Prove2me | solution 1 for Nikodym.LowerBound.LineIn.le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:21:41.905188+00:00
-- url     : https://prove2.me/submissions/e4645b80-0d65-4206-b977-71af7cc3ef5d

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}
namespace Nikodym.LowerBound
namespace LineIn
theorem _root_.solution (h : LineIn I b v) : I ≤ lineIdeal b v :=
  h
end LineIn
end Nikodym.LowerBound
