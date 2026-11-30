-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Simplex.restrict_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:23:41.846718+00:00
-- url     : https://prove2.me/submissions/1107fa5c-6d1e-487c-9327-38d485dcae78

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex
namespace NRR.FoxNeuwirthOrderComplex.Simplex
theorem _root_.solution
    (s : Simplex p d) (f : FaceMap m d) (i : Fin (m + 1)) :
    s.restrict f i = s (f i) :=
  rfl
end NRR.FoxNeuwirthOrderComplex.Simplex
