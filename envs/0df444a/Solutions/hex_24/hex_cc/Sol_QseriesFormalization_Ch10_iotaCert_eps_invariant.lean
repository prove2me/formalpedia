-- Prove2me | solution 1 for QseriesFormalization.Ch10.iotaCert_eps_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:47:13.450126+00:00
-- url     : https://prove2.me/submissions/39ad9671-9fe1-4896-af6e-36430d9ddce2

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Theorems.hex_ec.hex_42.Thm_QseriesFormalization_Ch10_lambdaOf_eps

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    (x : PhiInt) (c : SectorCert x) (cε : SectorCert (PhiInt.eps * x))
    (hδ : cε.δ = c.δ + 1) (hx : toF4 x ≠ (0, 0)) :
    iotaCert (PhiInt.eps * x) cε = iotaCert x c := by
  unfold iotaCert
  rw [hδ, lambdaOf_eps x hx]
  ring
end QseriesFormalization.Ch10
