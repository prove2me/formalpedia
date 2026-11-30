-- Prove2me | solution 1 for MacMahon.triple_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:06:19.023143+00:00
-- url     : https://prove2.me/submissions/ec21e06f-5edd-4688-8834-6bbd4f787d5e

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution : ∀ b : Fin 10, (triple b).card = 3 := by decide +kernel
end MacMahon
