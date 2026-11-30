-- Prove2me | solution 1 for MacMahon.rotations_distinct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:08.703846+00:00
-- url     : https://prove2.me/submissions/631a1699-38f4-4933-908b-d5281438720c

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
theorem _root_.solution : Function.Injective rotations := by decide +kernel
end MacMahon
