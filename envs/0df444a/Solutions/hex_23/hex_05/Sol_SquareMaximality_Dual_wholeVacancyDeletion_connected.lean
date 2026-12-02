-- Prove2me | solution 1 for SquareMaximality.Dual.wholeVacancyDeletion_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:03:39.598233+00:00
-- url     : https://prove2.me/submissions/98a61d07-ef91-4e41-a328-ddf6015c8bb8

import Definitions.hex_f0.hex_68.Def_SquareMaximality_Dual_PlanarMinorConstruction
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    {A : Finset Point}
    (hconn : (inducedGrid A).Connected) :
    (inducedGrid A).Connected :=
  hconn
end SquareMaximality.Dual
