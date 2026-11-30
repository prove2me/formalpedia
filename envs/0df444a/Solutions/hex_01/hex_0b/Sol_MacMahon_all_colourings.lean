-- Prove2me | solution 1 for MacMahon.all_colourings
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:51:52.58182+00:00
-- url     : https://prove2.me/submissions/bf718760-8950-43c4-8059-5d7d0a26d61a

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Theorems.hex_e9.hex_9a.Thm_MacMahon_orientedColouring_injective
public import Theorems.hex_78.hex_cd.Thm_MacMahon_card_variety
public import Theorems.hex_01.hex_fb.Thm_MacMahon_card_colourings

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution : Function.Bijective orientedColouring := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨orientedColouring_injective, ?_⟩
  rw [Fintype.card_prod, card_variety, Fintype.card_fin, card_colourings]
end MacMahon
