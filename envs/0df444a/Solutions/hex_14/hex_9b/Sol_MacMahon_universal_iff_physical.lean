-- Prove2me | solution 1 for MacMahon.universal_iff_physical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:43:37.643007+00:00
-- url     : https://prove2.me/submissions/25216d38-8a8a-4a4a-bc48-059ac04db07a

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Theorems.hex_d2.hex_d5.Thm_MacMahon_builds_iff_physical

set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon
namespace MacMahon
theorem _root_.solution (a : Inventory) : Universal a ↔ PhysicalUniversal a := by
  constructor <;> intro h i j hij
  · exact (builds_iff_physical a i j hij).mp (h i j hij)
  · exact (builds_iff_physical a i j hij).mpr (h i j hij)
end MacMahon
