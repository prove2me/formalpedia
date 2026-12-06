-- Prove2me | Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
-- name    : Tile_MRW20_Transport
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:38:44.088966+00:00
-- url     : https://prove2.me/theorems/4758f082-fb54-4fe5-9ced-9868a69884e1
-- title:
--   Tile.MRW20.Transport
-- statement:
--   Lattice transport for the MRW20 objects: fragility, pumpability, extent, and the eastward WLOG.
--
--   Definition layer of module `Tile.MRW20.Transport` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Transport.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_14.hex_9f.Def_Tile_ATAM_Transport2D

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D

open ATAM.Transport2D.LatticeSymmetry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Coordinate extent along axis `i` at least `H` (PLAN §1.2, S16; witness form of P8-2
Step 10): two occurrences whose `i`-coordinates differ by at least `H`.  For a finite word
this is `max − min ≥ H`; for a ray it needs no attained extremum. -/
def ExtentAtLeast {PortState : Type*} (w : TypedWord d PortState) (i : Fin d) (H : ℤ) :
    Prop :=
  ∃ a ∈ w, ∃ b ∈ w, H ≤ |b.1 i - a.1 i|

/-- Ray form of `ExtentAtLeast`: two indices. -/
def RayExtentAtLeast {PortState : Type*} {law : Model.InteractionLaw PortState} (R : TypedRay d law)
    (i : Fin d) (H : ℤ) : Prop :=
  ∃ u v : ℕ, H ≤ |(R.node v).1 i - (R.node u).1 i|

/-- **SL4 (node 37 normal form).**  `P` is in eastward normal form at radius `M` with seed
radius `R`: `P₀` at the origin, the last node on the east column `x = M` and off the
corners, every other node strictly inside the square of radius `M`, and the seed inside the
square of radius `R` (P8-2 Steps 3, 5). -/
structure EastCanonical (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (M R : ℤ) : Prop where
  head_origin : P.head.1 = 0
  last_east : P.last.1 0 = M
  last_inner : |P.last.1 1| < M
  inner : ∀ n ∈ P.nodes, n ≠ P.last → ∀ i, |n.1 i| < M
  seed_box : ∀ q ∈ S.seed.support, ∀ i, |q i| ≤ R

namespace Example

open ATAM.Paths.Example

end Example

end MRW20

end Tile


