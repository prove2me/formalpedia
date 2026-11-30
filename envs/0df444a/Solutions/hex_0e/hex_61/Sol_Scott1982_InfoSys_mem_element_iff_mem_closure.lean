-- Prove2me | solution 1 for Scott1982.InfoSys.mem_element_iff_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:14:35.935296+00:00
-- url     : https://prove2.me/submissions/c50e9535-d769-4c24-bcdb-a723eaa041fc

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) (a : α) :
    a ∈ x.carrier ↔ a ∈ sys.approxUnion x := by
  constructor
  · intro ha
    refine ⟨{a}, sys.con_sing a, ?_, ?_⟩
    · intro b hb
      have hb' : b ∈ ({a} : Finset α) := Finset.mem_coe.1 hb
      rw [Finset.mem_singleton] at hb'
      subst hb'
      exact ha
    · exact sys.ent_refl (sys.con_sing a) (Finset.mem_singleton_self a)
  · rintro ⟨u, hu, hsub, ha⟩
    exact x.closed u a hsub ha
end Scott1982.InfoSys
