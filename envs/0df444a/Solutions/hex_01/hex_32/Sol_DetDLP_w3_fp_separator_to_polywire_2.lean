-- Prove2me | solution 2 for DetDLP.w3_fp_separator_to_polywire
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:50:11.097568+00:00
-- url     : https://prove2.me/submissions/0e14cf63-1860-40c4-9c23-f3c13fd16911

import Definitions.hex_4c.hex_fb.Def_DetDLP_W3_WireCore
import Definitions.hex_d3.hex_4f.Def_DetDLP_W3_Separator
import Definitions.hex_04.hex_cd.Def_DetDLP_W3_ModMul
import Definitions.hex_89.hex_49.Def_DetDLP_PolyTBridge
import Theorems.hex_5f.hex_b5.Thm_DetDLP_fp_native_uniform_wiring

set_option autoImplicit false

namespace DetDLP

/-- Convert a uniform primitive-machine separator over fp queries into a `PolyT` wire family. -/
theorem _root_.solution (mul : w3_modMulInterface)
    (hsep : w3_Separator w3_fpQueries) : w3_polyWireFamily w3_fpQueries := by
  first
  | exact DetDLP.fp_native_uniform_wiring
  | (intros; exact DetDLP.fp_native_uniform_wiring)
  | (apply DetDLP.fp_native_uniform_wiring <;> first | assumption | infer_instance)

end DetDLP
