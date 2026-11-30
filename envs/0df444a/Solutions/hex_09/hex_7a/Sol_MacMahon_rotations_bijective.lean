-- Prove2me | solution 1 for MacMahon.rotations_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:24:38.310128+00:00
-- url     : https://prove2.me/submissions/3cad4569-4d56-41cb-8d0a-cc6861238256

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
theorem _root_.solution : ∀ n : Fin 24, Function.Bijective (rotations n) := by
  decide +kernel
end MacMahon
