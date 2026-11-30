-- Prove2me | solution 1 for NRR.FoxNeuwirth.cellularObstruction_reference_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:45:16.313963+00:00
-- url     : https://prove2.me/submissions/78bbf337-a477-4483-b366-0ba9060de529

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) :
    (cellularObstruction hp).referenceCount ≠ 0 :=
  (cellularObstruction hp).referenceCount_ne_zero
end NRR.FoxNeuwirth
