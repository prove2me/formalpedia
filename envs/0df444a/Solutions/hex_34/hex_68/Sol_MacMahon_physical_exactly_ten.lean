-- Prove2me | solution 1 for MacMahon.physical_exactly_ten
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:50:49.251127+00:00
-- url     : https://prove2.me/submissions/b896d6a1-d8a3-40e2-b1f5-8cb8bc5bb9b6

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Theorems.hex_3b.hex_c4.Thm_MacMahon_exactly_ten
public import Theorems.hex_14.hex_9b.Thm_MacMahon_universal_iff_physical


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution : Nat.card MinimumPhysicalInventory = 10 := by
  have e : MinimumInventory ≃ MinimumPhysicalInventory :=
    Equiv.subtypeEquivRight (fun a => by rw [universal_iff_physical])
  rw [← Nat.card_congr e]
  exact exactly_ten
end MacMahon
