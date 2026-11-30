-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.strictify_toElement_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:17.216151+00:00
-- url     : https://prove2.me/submissions/fc56fec7-1368-447a-9e00-799a54c44abd

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
import Theorems.hex_e5.hex_a5.Thm_Scott1982_InfoSys_botElement_le


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A B) (x : A.Element) :
    (strictify A B f).toElement x ≤ f.toElement x := by
  intro Z ⟨u, hu, ⟨_, _, hcase⟩⟩
  rcases hcase with hE | ⟨hf, _⟩
  · exact (botElement_le B (f.toElement x))
      (emptyEntails_mem_botElement B (hE Z (Finset.mem_singleton_self _)))
  · exact ⟨u, hu, hf⟩
end Scott1982.InfoSys.ApproximableMap
