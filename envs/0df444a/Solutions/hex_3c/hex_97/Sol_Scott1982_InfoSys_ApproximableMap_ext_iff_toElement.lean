-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.ext_iff_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:17:51.93666+00:00
-- url     : https://prove2.me/submissions/7c7a31b2-7bf4-45f4-82f9-5d04e104548f

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Theorems.hex_9e.hex_00.Thm_Scott1982_InfoSys_ApproximableMap_le_iff_toElement_le

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : InfoSys α} {B : InfoSys β}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f g : ApproximableMap A B) :
    f = g ↔ ∀ x : A.Element, f.toElement x = g.toElement x := by
  constructor
  · intro h x
    rw [h]
  · intro hpoint
    refine ApproximableMap.ext fun u v => ?_
    constructor
    · intro hrel
      exact (le_iff_toElement_le f g).2 (fun x => (hpoint x) ▸ le_rfl) hrel
    · intro hrel
      exact (le_iff_toElement_le g f).2 (fun x => (hpoint x).symm ▸ le_rfl) hrel
end Scott1982.InfoSys.ApproximableMap
