-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.relMap_unique_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:56:32.04986+00:00
-- url     : https://prove2.me/submissions/2d5a0611-f0fa-4f64-afe4-dfc3d211778a

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Theorems.hex_49.hex_a5.Thm_Scott1980_Neighborhood_ApproximableMap_relMap_toElementMap_embed
import Theorems.hex_06.hex_0f.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_below_unique
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V)
    (ha : f.toElementMap f.fixElement = f.fixElement) (g : (relSystem f.fixElement).Element)
    (hg : (relMap f ha).toElementMap g = g) :
    g = restrict f.fixElement f.fixElement (le_refl _) := by
  -- `embed g` is a fixed point of `f` below `fix f`, hence equals `fix f`.
  have hembfix : f.toElementMap (embed f.fixElement g) = embed f.fixElement g := by
    rw [← relMap_toElementMap_embed f ha g, hg]
  have heq : embed f.fixElement g = f.fixElement :=
    fixElement_below_unique f (embed_le f.fixElement g) hembfix
  -- transport along the iso.
  have h1 : restrict f.fixElement (embed f.fixElement g) (embed_le f.fixElement g) = g :=
    restrict_embed f.fixElement g
  -- both restricts agree because their underlying elements agree.
  have h2 : restrict f.fixElement (embed f.fixElement g) (embed_le f.fixElement g)
      = restrict f.fixElement f.fixElement (le_refl _) := by
    apply Element.ext
    intro X
    show (embed f.fixElement g).mem X ↔ f.fixElement.mem X
    rw [heq]
  rw [← h1, h2]
end Scott1980.Neighborhood.ApproximableMap
