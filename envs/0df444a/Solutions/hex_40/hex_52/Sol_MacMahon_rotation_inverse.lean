-- Prove2me | solution 1 for MacMahon.rotation_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:26:57.570542+00:00
-- url     : https://prove2.me/submissions/8900a004-e8b9-4849-a4c1-e629f10e0db8

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations

set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon
namespace MacMahon
theorem _root_.solution : ∀ r : Fin 24, ∃ s : Fin 24,
    ∀ f : Fin 6, rotations r (rotations s f) = f := by decide +kernel
end MacMahon
