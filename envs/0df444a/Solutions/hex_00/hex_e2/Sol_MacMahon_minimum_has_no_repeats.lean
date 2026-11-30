-- Prove2me | solution 1 for MacMahon.minimum_has_no_repeats
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:51:56.775108+00:00
-- url     : https://prove2.me/submissions/b96f08fa-74a9-4fe9-9b6f-7cd82dec4999

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Theorems.hex_96.hex_dd.Thm_MacMahon_winner_properties


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a)
    (ht : total a = 12) (h : Universal a) : ∀ p, a p ≤ 1 := by
  obtain ⟨b,rfl⟩ := (classification a hz ht).mp h
  exact (winner_properties b).2.2
end MacMahon
