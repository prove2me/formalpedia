-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.FaceMap.comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:23.240235+00:00
-- url     : https://prove2.me/submissions/e85dea59-085a-4c93-945d-d5823968d5f2

import Mathlib
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.FaceMap
theorem solution
    (f : FaceMap m d) (g : FaceMap l m) (i : Fin (l + 1)) :
    f.comp g i = f (g i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold f.comp; first | rfl | simp_all | ring | omega | grind | aesop)
