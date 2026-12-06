-- Prove2me | Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
-- name    : Tile_MRW20_RouteRegion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:53:12.726932+00:00
-- url     : https://prove2.me/theorems/c3fc7d0c-37a6-49ce-8e84-e9344b862d91
-- title:
--   Tile.MRW20.RouteRegion
-- statement:
--   MRW20 Claim 3.13: the translated route `E[r̂] + P_iP_j` and the region `D`.
--
--   Definition layer of module `Tile.MRW20.RouteRegion` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/RouteRegion.lean

import Definitions.hex_55.hex_02.Def_Tile_MRW20_RegionD
import Definitions.hex_a4.hex_38.Def_Tile_MRW20_Route_Candidate

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Vectors

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j : ℕ)

/-- `P_iP_j = pos(P_j) − pos(P_i)`: the pumping vector of the shield. -/
def fwdShift : Position 2 := pathPos P j - pathPos P i

variable {P i j}

end Vectors

section Embedded

/-- Micro points of the canonical embedding `E[r]` of a word `r` of positions: its tile centres
and the micro points of its bonds. -/
def EmbPt (r : List (Position 2)) (x : Point) : Prop :=
  (∃ y ∈ r, x = scale4Position y) ∨ ∃ e ∈ r.zip r.tail, ∃ t, t ≤ 4 ∧ x = segPt e.1 e.2 t

/-- Unit micro steps of the bonds of `E[r]`. -/
def EmbStep (r : List (Position 2)) (x y : Point) : Prop :=
  ∃ e ∈ r.zip r.tail, ∃ t, t < 4 ∧ x = segPt e.1 e.2 t ∧ y = segPt e.1 e.2 (t + 1)

/-- `E[r]` lies in the closed right shore of `κ`, edge-aware. -/
structure EmbeddedInClosedRight (κ : TwoEndedCut) (r : List (Position 2)) : Prop where
  pts : ∀ x, EmbPt r x → κ.ClosedRight x
  steps : ∀ x y, EmbStep r x y → ∀ e : UnitEdge, e.Traverses x y → κ.RightEdge e

end Embedded

section Claim313

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

variable (P i j) in
/-- `r̂ + P_iP_j`: the normalised route translated by the pumping vector. -/
def translatedRoute (r : List (Position 2)) : List (Position 2) :=
  r.map (Position.translate (fwdShift P i j))

/-- **Row 33 — Claim 3.13** (mrw. 1330–1331), statement: `E[r̂] + P_iP_j` is entirely in the
closed region `D`, edge-aware (every micro point in the closed right shore of `d`, every unit
micro step a `RightEdge` of `d`). -/
def TranslatedRouteInD (h : IsShield S P i j k) : Prop :=
  EmbeddedInClosedRight h.cutD (translatedRoute P i j (cutRoute h))

end Claim313

end Route

end MRW20

end Tile


