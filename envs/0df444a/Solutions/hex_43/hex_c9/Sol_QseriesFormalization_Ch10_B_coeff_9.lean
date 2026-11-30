-- Prove2me | solution 1 for QseriesFormalization.Ch10.B_coeff_9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:35:26.52744+00:00
-- url     : https://prove2.me/submissions/8ec9ba8d-9d81-4b05-b928-571c22978c03

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
namespace QseriesFormalization.Ch10
theorem _root_.solution : BCoeff 9 = 0 := by decide
end QseriesFormalization.Ch10
