-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixElement_le_of_pre_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:22:59.730782+00:00
-- url     : https://prove2.me/submissions/104c3e12-2de7-4823-9d6e-62c2b470ac07

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Theorems.hex_fd.hex_68.Thm_Scott1982_InfoSys_ApproximableMap_fixChain_subset_pre_fixed

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A) (x : A.Element)
    (hpre : f.toElement x ≤ x) : fixElement A f ≤ x := by
  intro a ⟨w, hw, ⟨hwCon, haCon, v0, hv0, hEnt⟩⟩
  obtain ⟨n, hn⟩ := hv0
  have hsub := fixChain_subset_pre_fixed A f x hpre hw hn
  have hEnta : A.Ent v0 a := hEnt a (Finset.mem_singleton_self _)
  exact x.closed v0 a hsub hEnta
end Scott1982.InfoSys.ApproximableMap
