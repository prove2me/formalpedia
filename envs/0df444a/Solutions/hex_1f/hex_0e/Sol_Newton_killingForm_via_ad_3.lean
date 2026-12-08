-- Prove2me | solution 3 for Newton.killingForm_via_ad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:03:00.344628+00:00
-- url     : https://prove2.me/submissions/2a78ce2c-377b-4f7e-9e7b-3698fc458997

import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
import Definitions.hex_f2.hex_7d.Def_Newton_Gauge_StructureConstants
set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
theorem solution [DecidableEq (Fin N)] (A B : SuNAlgebra N) :
    killingForm A B = trace (A.matrix * B.matrix) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold killingForm; try unfold trace; try unfold A.matrix; first | rfl | omega | ring | norm_num | simp_all | grind)
