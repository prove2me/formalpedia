-- Prove2me | solution 1 for SquareMaximality.tauRect_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:56.1118+00:00
-- url     : https://prove2.me/submissions/cbf819c0-5d28-42fc-b9fe-5ee1b11cde2a

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution (r s : ℕ) :
    tauRect r s = tau (rectangle 0 0 r s) :=
  rfl
end SquareMaximality
