-- Prove2me | solution 1 for Q812AM3.r398_img_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:40.143908+00:00
-- url     : https://prove2.me/submissions/c3baeb7e-3f0c-45ec-b69c-e0c817eaed05

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_bc.hex_c7.Thm_Q812AM3_ctxB_img_q837l
import Theorems.hex_67.hex_15.Thm_Q812AM3_inR_cases_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZK
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `ctx.brk = C ∉ {0, -1}`

`slowB2`: from `0x100bc10` with `avail_meta_areas = 0` and `ctx.brk = C ∉ {0, -1}`: `pRun`, then
`b2Run`; a failed `brk` goes on through `mTail` (the `mmap` branch); a successful `brk` is handed to
`HOK` (the tail from `0x100bd28`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem r398_img_q837l_oai {a : BitVec 64} (h : R398 a) : InImage a := by
  obtain ⟨i, hi, e⟩ := inR_cases_q837l h (by decide)
  subst e; exact ctxB_img_q837l 0x398 i (by omega)

end Q812AM3
end

theorem solution : type_of% @Q812AM3.r398_img_q837l_oai := @Q812AM3.r398_img_q837l_oai
