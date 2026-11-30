-- Prove2me | solution 1 for Scott1982.InfoSys.compact_closure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:55.177135+00:00
-- url     : https://prove2.me/submissions/9fa8287c-5a96-4d59-9f30-669fd52795b6

import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Theorems.hex_1e.hex_98.Thm_Scott1982_InfoSys_closure_le_element
import Theorems.hex_48.hex_ec.Thm_Scott1982_InfoSys_directedSup_carrier_eq_union
import Theorems.hex_bd.hex_f1.Thm_Scott1982_InfoSys_subset_closure


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (S : Set sys.Element) (hne : S.Nonempty) (hdir : sys.IsDirected S)
    {u : Finset α} (hu : u ∈ sys.Con)
    (hle : sys.closure u hu ≤ sys.directedSup S hne hdir) :
    ∃ z ∈ S, sys.closure u hu ≤ z := by
  have huU : (u : Set α) ⊆ sys.familyUnionCarrier S := by
    intro a ha
    have : a ∈ (sys.directedSup S hne hdir).carrier :=
      hle (sys.subset_closure hu (Finset.mem_coe.2 ha))
    rwa [sys.directedSup_carrier_eq_union S hne hdir] at this
  obtain ⟨z, hz, huZ⟩ := sys.exists_mem_of_subset_directedUnion S hne hdir u huU
  exact ⟨z, hz, sys.closure_le_element z hu huZ⟩
end Scott1982.InfoSys
