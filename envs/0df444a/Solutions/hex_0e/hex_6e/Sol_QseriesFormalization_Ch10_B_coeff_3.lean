-- Prove2me | solution 1 for QseriesFormalization.Ch10.B_coeff_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:25:14.425049+00:00
-- url     : https://prove2.me/submissions/969167ac-3e17-4307-9444-2289b258b14e

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
namespace QseriesFormalization.Ch10
theorem _root_.solution : BCoeff 3 = -2 := by decide
end QseriesFormalization.Ch10
