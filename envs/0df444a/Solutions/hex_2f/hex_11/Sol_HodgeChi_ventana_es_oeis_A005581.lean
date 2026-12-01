-- Prove2me | solution 1 for HodgeChi.ventana_es_oeis_A005581
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:01.154275+00:00
-- url     : https://prove2.me/submissions/326cfbbc-7f43-4cb2-aee2-67838cb6a5bc

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : Int) :
    (d - 1) * (d - 2) * (d - 3) - 6 * (d - 3) = (d - 4) * (d - 3) * (d + 1) := by
  ring
end HodgeChi
