-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.Simplex.restrict_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:23.969959+00:00
-- url     : https://prove2.me/submissions/d280e725-4e05-4e9a-a456-6d00644ce7aa

import Mathlib
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex
theorem solution
    (s : Simplex p d) (f : FaceMap m d) (i : Fin (m + 1)) :
    s.restrict f i = s (f i) := by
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
  | (try unfold s.restrict; first | rfl | simp_all | ring | omega | grind | aesop)
