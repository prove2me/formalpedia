-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise627.otimes_unitPt_collapse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:45.20115+00:00
-- url     : https://prove2.me/submissions/287992d3-0d6e-4022-a832-c474712bf248

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_1c.hex_af.Def_Scott1980_Neighborhood_Exercise627

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise627
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
namespace Scott1980.Neighborhood.Exercise627
theorem _root_.solution :
    ∀ W, (otimesTok twoPt unitPt).mem W → W = (otimesTok twoPt unitPt).master := by
  rintro W (rfl | ⟨X, Y, _, hY, _, hYne, rfl⟩)
  · rfl
  · exact absurd hY hYne
end Scott1980.Neighborhood.Exercise627
