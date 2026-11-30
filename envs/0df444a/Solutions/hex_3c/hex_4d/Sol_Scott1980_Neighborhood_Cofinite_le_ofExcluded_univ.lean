-- Prove2me | solution 1 for Scott1980.Neighborhood.Cofinite.le_ofExcluded_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:57:40.111017+00:00
-- url     : https://prove2.me/submissions/faad362c-adfb-4595-a077-86d00bf71992

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_dd.Def_Scott1980_Neighborhood_Exercise116

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Cofinite
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Cofinite
theorem _root_.solution (x : cofiniteSystem.Element) :
    x ≤ ofExcluded Set.univ := by
  intro Y hY
  exact ⟨x.sub hY, Set.subset_univ _⟩
end Scott1980.Neighborhood.Cofinite
