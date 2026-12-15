-- Prove2me | solution 1 for Q812L2.valid_congr_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:24.42062+00:00
-- url     : https://prove2.me/submissions/3b56806f-f0e5-48e0-8cbd-f2d122cc8389

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Theorems.hex_47.hex_91.Thm_Q812L2_allPerm_congr_q837l

section
-- module Solutions.Q837L.Q812.L2Mmap
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

/-! ## Instructions -/

/-! ## The kernel's non-fixed anonymous `mmap` -/

theorem valid_congr_q837l_oai {m m' : Memory} {base : BitVec 64} {size : Nat} (hp : ∀ a, m'.perm a = m.perm a)
    (h : ValidMmapAddr m base size) : ValidMmapAddr m' base size := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  unfold Mem.canMap at *
  rw [allPerm_congr_q837l hp]; exact h6

end Q812L2
end

theorem solution : type_of% @Q812L2.valid_congr_q837l_oai := @Q812L2.valid_congr_q837l_oai
