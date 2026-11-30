-- Prove2me | solution 1 for QseriesFormalization.Ch10.beta_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:28:38.00274+00:00
-- url     : https://prove2.me/submissions/63ea19f0-5208-4e85-bba8-f23f3bc78231

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k r : Int) : InL (beta k r) := by
  unfold InL beta
  use k
  ring
end QseriesFormalization.Ch10
