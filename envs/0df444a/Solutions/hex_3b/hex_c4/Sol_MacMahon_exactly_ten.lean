-- Prove2me | solution 1 for MacMahon.exactly_ten
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:52:19.219998+00:00
-- url     : https://prove2.me/submissions/a1764251-b5ef-4e7f-9357-3431db8120fb

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution : Nat.card MinimumInventory = 10 := by
  rw [← Nat.card_congr minimumEquiv]
  simp
end MacMahon
