-- Prove2me | solution 1 for MacMahon.card_colourings
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:45:06.418862+00:00
-- url     : https://prove2.me/submissions/9c2e714a-8f4b-476e-811a-2fc06108b2a7

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution : Fintype.card Colouring = 720 := by
  rw [Fintype.card_equiv colourEquiv]
  norm_num
end MacMahon
