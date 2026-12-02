-- Prove2me | solution 2 for DetDLP.w3_fp_native_wire_programs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:42:26.166209+00:00
-- url     : https://prove2.me/submissions/d3d5fc85-7f75-420e-94a5-d23dff31e8a8

import Definitions.hex_4c.hex_fb.Def_DetDLP_W3_WireCore
import Definitions.hex_04.hex_cd.Def_DetDLP_W3_ModMul
import Theorems.hex_5f.hex_b5.Thm_DetDLP_fp_native_uniform_wiring
set_option autoImplicit false
open DetDLP
theorem solution (mul : w3_modMulInterface) : w3_polyWireFamily w3_fpQueries := by
  first
  | exact DetDLP.fp_native_uniform_wiring
  | (intros; exact DetDLP.fp_native_uniform_wiring)
  | (apply DetDLP.fp_native_uniform_wiring <;> first | assumption | infer_instance)
