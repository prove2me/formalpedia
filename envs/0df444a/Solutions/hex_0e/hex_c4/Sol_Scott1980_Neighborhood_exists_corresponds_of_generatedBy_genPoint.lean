-- Prove2me | solution 1 for Scott1980.Neighborhood.exists_corresponds_of_generatedBy_genPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:24.5934+00:00
-- url     : https://prove2.me/submissions/80040d8e-a0b2-4a2e-9154-9df803e3d942

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution {Y : Set (ℕ → Bool)}
    (hY : GeneratedBy genPoint Y) : ∃ X, Corresponds X Y := by
  obtain ⟨φ, hφ⟩ := generatedBy_iff_exists_evalSet'.mp hY
  exact ⟨evalSet φ, φ, rfl, hφ⟩
end Scott1980.Neighborhood
