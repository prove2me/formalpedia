-- Prove2me | solution 1 for MacMahon.physical_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:50:48.079937+00:00
-- url     : https://prove2.me/submissions/c1184282-0541-4eff-9ab2-017d172828f0

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Theorems.hex_14.hex_9b.Thm_MacMahon_universal_iff_physical


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a) (ht : total a = 12) :
    PhysicalUniversal a ↔ ∃ b : Fin 10, a = winner b := by
  rw [← universal_iff_physical, classification a hz ht]
end MacMahon
