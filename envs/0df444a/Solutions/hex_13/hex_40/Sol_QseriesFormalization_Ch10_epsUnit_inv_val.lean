-- Prove2me | solution 1 for QseriesFormalization.Ch10.epsUnit_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:37:34.480487+00:00
-- url     : https://prove2.me/submissions/6ac85f23-f1aa-4018-a43d-a4304ee3d8f7

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution : ((epsUnit⁻¹ : PhiIntˣ) : PhiInt) = PhiInt.epsInv := rfl
end QseriesFormalization.Ch10
