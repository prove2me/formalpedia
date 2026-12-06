-- Prove2me | Definitions.hex_b5.hex_fc.Def_Tile_MRW20_Init
-- name    : Tile_MRW20_Init
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:00:17.70502+00:00
-- url     : https://prove2.me/theorems/b5fcfa7c-9954-424e-9f4e-3cd7fec6f4b5
-- title:
--   Tile.MRW20.Init
-- statement:
--   MRW20 Claim 3.15: the initial contact `(u₀, m₀, v₀)`.
--
--   Definition layer of module `Tile.MRW20.Init` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Init.lean

import Definitions.hex_8c.hex_95.Def_Tile_MRW20_TwoWay
import Definitions.hex_3f.hex_c5.Def_Tile_MRW20_Route_Contacts
import Definitions.hex_ae.hex_60.Def_Tile_Geometry_Planar_TwoEndedCutContact

namespace Tile

namespace MRW20

namespace Init

open Geometry Geometry.Planar ATAM ATAM.Paths Route TwoWay

variable {Label : Type*} [DecidableEq Label]

/-- Total accessor of a word of positions. -/
def rv (r : List (Position 2)) (n : ℕ) : Position 2 := r.getD n 0

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 35a.**  A translated contact at route index `a`: `r̂_a + P_iP_j = pos(P_v)`,
`i+1 ≤ v ≤ k`. -/
def Contact (h : IsShield S P i j k) (a v : ℕ) : Prop :=
  i + 1 ≤ v ∧ v ≤ k ∧ Position.translate (fwdShift P i j) (rv (cutRoute h) a) = pathPos P v

section Crossing

end Crossing

section Run

end Run

section Micro

/-- A point of `g₀ = concat(L_{m₀}^←, E[P_{m₀..k}], [P_k, l^k(0)], l^k)` (mrw. 1937–1939 at
`n = 0`; ShieldInduction's `StateBoundaryPoint P k m₀ (initialCurve P m₀)`, whose curve part
`{initialCurve P m₀ z | z ≤ 0}` is `L_{m₀}`). -/
def InitBoundaryPoint (P : TypedPath 2 S.glue.interactionLaw) (k m₀ : ℕ) (x : Point) : Prop :=
  x ∈ domRay P m₀ ∨ (∃ s, 4 * m₀ ≤ s ∧ s ≤ 4 * k + 2 ∧ embPt P s = x) ∨
    OnOpenRay (glueMid P k) north x

/-- A point of the closed exit half bond `[P_k, l^k(0)]` (ShieldInduction's `ExitHalfPoint`). -/
def ExitHalf (P : TypedPath 2 S.glue.interactionLaw) (k : ℕ) (x : Point) : Prop :=
  ∃ s, 4 * k ≤ s ∧ s ≤ 4 * k + 2 ∧ embPt P s = x

end Micro

section Claim315

end Claim315

end Init

end MRW20

end Tile


