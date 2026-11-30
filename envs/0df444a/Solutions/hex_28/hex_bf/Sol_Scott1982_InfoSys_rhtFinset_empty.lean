-- Prove2me | solution 1 for Scott1982.InfoSys.rhtFinset_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:10:16.275951+00:00
-- url     : https://prove2.me/submissions/8059f4de-52e6-4a77-a264-a9dccd3dc697

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_01.hex_00.Def_Scott1982_Sum

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys
theorem _root_.solution : rhtFinset (∅ : Finset (SumToken α β)) = ∅ := by
  ext y
  constructor
  · intro hy
    exact False.elim (Finset.notMem_empty _ ((mem_rhtFinset).1 hy))
  · intro hy
    exact False.elim (Finset.notMem_empty y hy)
end Scott1982.InfoSys
