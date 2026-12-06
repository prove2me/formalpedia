-- Prove2me | Definitions.hex_5d.hex_5e.Def_Tile_MRW20_RouteRegionExchange
-- name    : Tile_MRW20_RouteRegionExchange
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:57:18.901236+00:00
-- url     : https://prove2.me/theorems/5d5e6596-2533-4f2e-aad1-c57f9dad5e50
-- title:
--   Tile.MRW20.RouteRegionExchange
-- statement:
--   Claim 3.13: exchange tools against the selected route.
--
--   Definition layer of module `Tile.MRW20.RouteRegionExchange` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/RouteRegionExchange.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0c.hex_5d.Def_Tile_MRW20_RouteRegionCut

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Turn

end Turn

section Rho

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- The facts `ContactWalk` of `r̂ = cutRoute h`. -/
theorem qStar_contact (h : IsShield S P i j k) :
    ContactWalk h (routePath (qStar_admissible h)) :=
  routePath_contact (qStar_admissible h)

/-- **The route cut `ρ` of the selected route** (mrw. 1349–1355). -/
noncomputable def rho (h : IsShield S P i j k) : TwoEndedCut := rcCut (qStar_contact h)

/-- `r̂` as a lattice path. -/
noncomputable abbrev rW (h : IsShield S P i j k) : LatticePath 2 := routePath (qStar_admissible h)

theorem rW_vertices (h : IsShield S P i j k) : (rW h).vertices = cutRoute h := rfl

/-- The `q*`-predecessor of the route vertex `g`: `P_i` for `g = 0`, `r̂_{g−1}` otherwise. -/
noncomputable def rPred (h : IsShield S P i j k) (g : ℕ) : Position 2 :=
  if g = 0 then pathPos P i else (rW h).vertexAt (g - 1)

end Rho

section Adm

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- An inserted bond `A B`: an edge of `G'` whose micro points are in the workspace `C` and whose
unit micro steps are `RightEdge`s of `c`. -/
def InsBond (h : IsShield S P i j k) (A B : Position 2) : Prop :=
  GraphEdge P i j k A B ∧ (∀ σ ≤ 4, h.cut.ClosedRight (segPt A B σ)) ∧
    ∀ σ < 4, ∀ E : UnitEdge, E.Traverses (segPt A B σ) (segPt A B (σ + 1)) → h.cut.RightEdge E

/-- A checked terminal: the terminal contact, and the terminal half segment in `C`, edge-aware. -/
def TermOK (h : IsShield S P i j k) (q : List (Position 2)) : Prop :=
  Terminal P k q ∧ (∀ x, TerminalPt P k q x → h.cut.ClosedRight x) ∧
    ∀ x y, UnitStep x y → TerminalPt P k q x → TerminalPt P k q y →
      ∀ E : UnitEdge, E.Traverses x y → h.cut.RightEdge E

end Adm

end Route

end MRW20

end Tile


