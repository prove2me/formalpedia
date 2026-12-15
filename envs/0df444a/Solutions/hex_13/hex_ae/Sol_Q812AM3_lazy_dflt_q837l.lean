-- Prove2me | solution 1 for Q812AM3.lazy_dflt_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:55.968993+00:00
-- url     : https://prove2.me/submissions/34020045-4ba7-494a-8dcc-534a1c5e3c53

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch's `TailH`

`bytes_tr'` (bytes kept with permissions and metadata kept on the read-write bytes),
`u64_same`, `ctxW_cases`, `inR_sub` / `sub_inR` (ranges against `(a - x).toNat`), `getElem_snoc`,
`mArgs` (the new page and reservation of the branch).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem lazy_dflt_q837l_oai {m : Memory} {a : BitVec 64} (h : m.vmMeta a = some VmMeta.defaultMeta) :
    m.isLazyFree a = false := by
  have e : m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
    unfold Mem.isLazyFree Mem.vmMeta
    rcases m.cells a with _ | ⟨_ | ⟨pp, v⟩, x⟩ <;> rfl
  rw [e, h]; rfl

end Q812AM3
end

theorem solution : type_of% @Q812AM3.lazy_dflt_q837l_oai := @Q812AM3.lazy_dflt_q837l_oai
