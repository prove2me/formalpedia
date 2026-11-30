-- Prove2me | solution 1 for Nikodym.LowerBound.LineIn.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:27:44.737542+00:00
-- url     : https://prove2.me/submissions/5f1504b7-72b5-4b46-ae6f-7457ef9be77f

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
theorem _root_.solution {J : Ideal (MvPolynomial (Fin d) K)} (hJI : J ≤ I) (h : LineIn I b v) :
    LineIn J b v :=
  hJI.trans h
end LineIn
end Nikodym.LowerBound
