-- Prove2me | Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility
-- name    : Tile_Geometry_Planar_Visibility
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:17:31.191326+00:00
-- url     : https://prove2.me/theorems/5fe8a082-de78-4b90-b625-c397404ffd25
-- title:
--   Tile.Geometry.Planar.Visibility
-- statement:
--   Open-ray visibility and its sign transport.
--
--   Definition layer of module `Tile.Geometry.Planar.Visibility` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/Visibility.lean

import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
import Definitions.hex_38.hex_3f.Def_Tile_Geometry_LatticePath

namespace Tile

namespace Geometry

namespace Planar

/-- An obstacle segment or bond: an ordered pair of tile positions (the segment from `4a`
to `4b` on the microgrid). -/
abbrev Segment := Position 2 × Position 2

/-- The microgrid point `x` lies in the closed axis-parallel box spanned by `a` and `b`;
for an axis-parallel segment this is the closed segment. -/
def OnSegment (a b x : Point) : Prop :=
  ((a.1 ≤ x.1 ∧ x.1 ≤ b.1) ∨ (b.1 ≤ x.1 ∧ x.1 ≤ a.1)) ∧
    ((a.2 ≤ x.2 ∧ x.2 ≤ b.2) ∨ (b.2 ≤ x.2 ∧ x.2 ≤ a.2))

/-- The microgrid point `x` lies on the open ray from `m` in direction `e`. -/
def OnOpenRay (m : Point) (e : Direction 2) (x : Point) : Prop :=
  ∃ k : ℤ, 0 < k ∧ x.1 = m.1 + k * (stepVector e).1 ∧ x.2 = m.2 + k * (stepVector e).2

/-- The segment of `s` contains the microgrid point `x`. -/
def SegmentHits (s : Segment) (x : Point) : Prop :=
  OnSegment (scale4Position s.1) (scale4Position s.2) x

/-- **VIS0 visibility** (plan §7.3): the open ray from the midpoint of the bond `(p, q)` in
the viewing direction `e` meets no segment of the obstacle set `O`. -/
def VisibleFrom (O : Set Segment) (e : Direction 2) (p q : Position 2) : Prop :=
  ∀ s ∈ O, ∀ x, OnOpenRay (scale4Midpoint p q) e x → ¬SegmentHits s x

/-- The segment `s` is a horizontal bond in tile column `c` (between `x = c` and
`x = c + 1`) at row `r`. -/
def HorizontalAt (s : Segment) (c r : ℤ) : Prop :=
  s.1 1 = r ∧ s.2 1 = r ∧ ((s.1 0 = c ∧ s.2 0 = c + 1) ∨ (s.1 0 = c + 1 ∧ s.2 0 = c))

instance (s : Segment) (c r : ℤ) : Decidable (HorizontalAt s c r) := by
  unfold HorizontalAt; infer_instance

theorem position2_ext {a b : Position 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext j
  fin_cases j
  · exact h0
  · exact h1

/-- The bonds of a lattice path as an obstacle set (MW17's path-only visibility). -/
def pathObstacles (P : LatticePath 2) : Set Segment := {s | s ∈ P.bonds}

end Planar

end Geometry

end Tile


