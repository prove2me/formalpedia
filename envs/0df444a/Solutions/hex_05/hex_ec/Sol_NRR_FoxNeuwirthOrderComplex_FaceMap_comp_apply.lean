-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.FaceMap.comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:23:41.054351+00:00
-- url     : https://prove2.me/submissions/d0603025-dec3-4f3b-9fb8-79484ea0b616

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.FaceMap
namespace NRR.FoxNeuwirthOrderComplex.FaceMap
theorem _root_.solution
    (f : FaceMap m d) (g : FaceMap l m) (i : Fin (l + 1)) :
    f.comp g i = f (g i) :=
  rfl
end NRR.FoxNeuwirthOrderComplex.FaceMap
