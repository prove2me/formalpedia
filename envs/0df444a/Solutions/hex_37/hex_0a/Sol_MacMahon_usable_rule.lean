-- Prove2me | solution 1 for MacMahon.usable_rule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:07:24.443187+00:00
-- url     : https://prove2.me/submissions/3bdfef6f-3341-481d-8f1b-66c999ec5aae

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
theorem _root_.solution : ∀ i j : Label, i ≠ j → ∀ p : Pair,
    Usable (i,j) p ↔ p.1 ≠ p.2 ∧
      (p = (i,j) ∨ (p.1 ≠ i ∧ p.2 ≠ j ∧ p ≠ (j,i))) := by decide +kernel
end MacMahon
