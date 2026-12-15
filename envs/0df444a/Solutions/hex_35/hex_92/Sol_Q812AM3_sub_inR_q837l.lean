-- Prove2me | solution 1 for Q812AM3.sub_inR_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:10.386425+00:00
-- url     : https://prove2.me/submissions/179c0c43-c38b-45a0-a3f0-49da44c00286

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

theorem sub_inR_q837l_oai {x a : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (h : (a - x).toNat < n) :
    InRange x n a := by
  unfold InRange; rw [BitVec.toNat_sub] at h; have := x.isLt; have := a.isLt
  by_cases hc : x.toNat ≤ a.toNat
  · omega
  · exfalso
    have : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat + a.toNat := Nat.mod_eq_of_lt (by omega)
    omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.sub_inR_q837l_oai := @Q812AM3.sub_inR_q837l_oai
