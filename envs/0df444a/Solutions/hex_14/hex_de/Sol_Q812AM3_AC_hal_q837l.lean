-- Prove2me | solution 1 for Q812AM3.AC.hal_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:27.835866+00:00
-- url     : https://prove2.me/submissions/3c07fb8f-da03-48cb-bc1b-2f1a8e73fb3f

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_02.hex_02.Thm_Q812AM3_AC_sp80_q837l
import Theorems.hex_63.hex_1a.Thm_Q812AM3_fB_nat_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_J
/-!
# q812 `__malloc_alloc_meta` (Brief R): word bookkeeping and the registers at the return

* slot and context words: their bytes, their writability, and when two of them are apart;
* `frameRd`: the frame read back through writes off `others`;
* `retRegs`: the callee-saved registers at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

/-! ## Words -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.hal_q837l_oai (c : AC env p s) : (fB (s false).sp).toNat % 16 = 0 := by
  rw [fB_nat_q837l c.sp80_q837l]; have := c.sp80_q837l; have := c.al false; omega

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.AC.hal_q837l_oai := @Q812AM3.AC.hal_q837l_oai
