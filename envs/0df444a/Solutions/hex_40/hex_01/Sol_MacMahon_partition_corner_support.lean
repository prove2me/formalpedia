-- Prove2me | solution 1 for MacMahon.partition_corner_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:07:28.925603+00:00
-- url     : https://prove2.me/submissions/fe672f55-e1b5-4d43-849b-282f76bac6c7

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence

set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon
namespace MacMahon
theorem _root_.solution : ∀ b : Fin 10, ∀ p : Pair,
    HasCorner p (partitionCorner b) → winner b p = 1 := by decide +kernel
end MacMahon
