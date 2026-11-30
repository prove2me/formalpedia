-- Prove2me | solution 1 for Scott1982.InfoSys.familyInf_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:43.750272+00:00
-- url     : https://prove2.me/submissions/acb3f0fa-f349-4e0e-8635-6cbe096b2ad6

import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Theorems.hex_b6.hex_c5.Thm_Scott1982_InfoSys_familyInf_le
import Theorems.hex_26.hex_3b.Thm_Scott1982_InfoSys_le_familyInf

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (S : Set sys.Element) (hne : S.Nonempty) {z : sys.Element} :
    z ≤ sys.familyInf S hne ↔ ∀ x ∈ S, z ≤ x :=
  ⟨fun hz _x hx => le_trans hz (sys.familyInf_le S hne hx), sys.le_familyInf S hne⟩
end Scott1982.InfoSys
