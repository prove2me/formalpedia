-- Prove2me | solution 1 for Scott1980.Neighborhood.isOpen_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:49.441217+00:00
-- url     : https://prove2.me/submissions/32c5aaf5-4561-4273-99a8-c3828dd82fa7

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
import Theorems.hex_f9.hex_50.Thm_Scott1980_Neighborhood_generatedBy_genPoint_isClopen
import Theorems.hex_b7.hex_36.Thm_Scott1980_Neighborhood_generatedBy_genPoint_box

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution (I : Finset ℕ) (f : ℕ → Bool) : IsOpen (box I f) :=
  (generatedBy_genPoint_isClopen (generatedBy_genPoint_box I f)).isOpen
end Scott1980.Neighborhood
