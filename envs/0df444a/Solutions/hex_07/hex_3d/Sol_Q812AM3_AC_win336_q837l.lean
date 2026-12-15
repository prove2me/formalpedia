-- Prove2me | solution 1 for Q812AM3.AC.win336_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:31:40.209662+00:00
-- url     : https://prove2.me/submissions/4238ad0b-4389-4b2b-a489-f7a3bffebf6a

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.sp (c : AC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_S
/-!
# q812 `__malloc_alloc_meta` (Brief R): the stop of the slow path

`ist st σ`: `st` initialized (`secret := σ`, `initDone := 1`; `st` itself on the paths from an
initialized allocator). `slowFin`: `QA` at the return of a slow path that carved the first slot of
a new `meta_area` page `a.P` (pure state `carveSt (npSt (ist p.st σ) a)`), from the final memory's
relation to the entry memory (bytes changed only in the stack window, the allocator's static data,
the old last page's `next` word and the new mappings `NR`; permissions only in `NR`), the OS state
(the physical budget down by one page, the other fields but `brk` kept) and the path's region
facts.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.win336_q837l_oai (c : AC env p s) (b : Bool) {x : BitVec 64} (h : Win (s false).sp 336 x) :
    stackBelow p.stackLo (s b).sp x := by
  have h1 := (c.stk_q837l false).1; unfold allocMetaStack at h1
  unfold Win at h; unfold stackBelow; rw [c.sp b]; omega

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.AC.win336_q837l_oai := @Q812AM3.AC.win336_q837l_oai
