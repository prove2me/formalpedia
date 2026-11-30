-- Prove2me | solution 1 for MacMahon.varieties_distinct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:26:24.667641+00:00
-- url     : https://prove2.me/submissions/7c7de4df-fde6-42c3-839a-bf9a9e20a196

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
theorem _root_.solution : ∀ i j : Label, i ≠ j → ∀ u v : Label, u ≠ v →
    ∀ r : Fin 24, (∀ f : Fin 6, faceColours i j (rotations r f) = faceColours u v f) →
    i = u ∧ j = v := by decide +kernel
end MacMahon
