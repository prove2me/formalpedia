-- Prove2me | solution 1 for NRR.connected_univ_not_open_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:03.055602+00:00
-- url     : https://prove2.me/submissions/3d65ea5c-2093-4468-9deb-505cdcb55898

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers

set_option autoImplicit true
open NRR
namespace NRR
theorem _root_.solution
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    {L U : Set Y}
    (hL : IsOpen L) (hU : IsOpen U)
    (hdisj : Disjoint L U) (hcover : L ∪ U = Set.univ)
    {l u : Y} (hl : l ∈ L) (hu : u ∈ U) :
    False := by
  have hpre : IsPreconnected (Set.univ : Set Y) := isPreconnected_univ
  have hsub : (Set.univ : Set Y) ⊆ L ∪ U := by rw [hcover]
  have hLne : (Set.univ ∩ L).Nonempty := ⟨l, Set.mem_univ l, hl⟩
  have hUne : (Set.univ ∩ U).Nonempty := ⟨u, Set.mem_univ u, hu⟩
  obtain ⟨z, _, hzL, hzU⟩ := hpre L U hL hU hsub hLne hUne
  exact hdisj.le_bot ⟨hzL, hzU⟩
end NRR
