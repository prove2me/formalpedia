-- Prove2me | Definitions.hex_8c.hex_95.Def_Tile_MRW20_TwoWay
-- name    : Tile_MRW20_TwoWay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:57:56.130901+00:00
-- url     : https://prove2.me/theorems/8c95124f-1dc6-4578-b62e-e6a53ac14f6b
-- title:
--   Tile.MRW20.TwoWay
-- statement:
--   MRW20 Claim 3.14: one common route word growing after both prefixes, or a conflict.
--
--   Definition layer of module `Tile.MRW20.TwoWay` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/TwoWay.lean

import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored

namespace Tile

namespace MRW20

namespace TwoWay

open Geometry Geometry.Planar ATAM ATAM.Paths Route

variable {Label : Type*} [DecidableEq Label]

section Steps

variable {law : Model.InteractionLaw (GluePort Label)}

end Steps

section Grow

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

end Grow

section RouteFacts

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end RouteFacts

section Common

variable {S : System 2 Label}

section Defs

variable (P : TypedPath 2 S.glue.interactionLaw) (i j k : ℕ)

/-- `x = pos(P_a)` for some `i+1 ≤ a ≤ k`. -/
def OrigAt (x : Position 2) : Prop := ∃ a, i + 1 ≤ a ∧ a ≤ k ∧ pathPos P a = x

/-- `x = pos(P_b) + P_jP_i` for some `j+1 ≤ b ≤ k`. -/
def TransAt (x : Position 2) : Prop :=
  ∃ b, j + 1 ≤ b ∧ b ≤ k ∧ Position.translate (backShift P i j) (pathPos P b) = x

/-- **Row 34 (mrw. 1673–1676).**  The two copies `P_{i+1..k}` and `P_{j+1..k} + P_jP_i` put
different tile types at `x`. -/
def ConflictAt (x : Position 2) : Prop :=
  ∃ a b, i + 1 ≤ a ∧ a ≤ k ∧ j + 1 ≤ b ∧ b ≤ k ∧ pathPos P a = x ∧
    Position.translate (backShift P i j) (pathPos P b) = x ∧ (pathNode P a).2 ≠ (pathNode P b).2

/-- **Row 34 (mrw. 1678–1684).**  The tile of `R` at a route position: `P_a` if `x = pos(P_a)`,
else `P_b + P_jP_i`. -/
noncomputable def routeTile (x : Position 2) : TileType 2 (GluePort Label) := by
  classical exact
    if hx : OrigAt P i k x then (pathNode P hx.choose).2
    else if hx' : TransAt P i j k x then (pathNode P hx'.choose).2 else P.head.2

/-- The node of `R` at a route position. -/
noncomputable def routeNode (x : Position 2) : Node 2 (GluePort Label) := (x, routeTile P i j k x)

/-- **Row 34, "R conflicts with neither copy"**: a node agrees with every tile of
`P_{i+1..k}` and of `P_{j+1..k} + P_jP_i` at its position. -/
def AgreesBoth (n : Node 2 (GluePort Label)) : Prop :=
  (∀ a, i + 1 ≤ a → a ≤ k → pathPos P a = n.1 → (pathNode P a).2 = n.2) ∧
    ∀ b, j + 1 ≤ b → b ≤ k → Position.translate (backShift P i j) (pathPos P b) = n.1 →
      (pathNode P b).2 = n.2

end Defs

variable {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

open Classical in
/-- **Row 34.**  The longest prefix of `r̂` without a conflict position (`r̂_{0..s₀−1}`). -/
noncomputable def cleanPrefix (h : IsShield S P i j k) : List (Position 2) :=
  (cutRoute h).takeWhile fun x => !decide (ConflictAt P i j k x)

/-- **Row 34 — the common route word `R`** (mrw. 1678–1684). -/
noncomputable def commonWord (h : IsShield S P i j k) : TypedWord 2 (GluePort Label) :=
  (cleanPrefix h).map (routeNode P i j k)

end Common

section Witness

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 34, conflict branch (S23: the actual conflicting tile is appended).**  Either
`P_{0..i} R z` is seed-anchored with `z` in the workspace `C` at `pos(P_a)`, `i+1 ≤ a ≤ k`, with
a tile type different from `P_a`; or `P_{0..j}(R + P_iP_j) z` is seed-anchored with `z` in `D`
at `pos(P_b)`, `j+1 ≤ b ≤ k`, with a tile type different from `P_b`.  In both cases `z` sits on
the next route vertex: `pos(R) ++ [z.1] <+: r̂` (resp. `pos(R) ++ [z.1 + P_jP_i] <+: r̂`). -/
def RouteConflict (h : IsShield S P i j k) (parent : Node 2 (GluePort Label))
    (R : TypedWord 2 (GluePort Label)) : Prop :=
  (∃ z : Node 2 (GluePort Label), ∃ W : TypedPath 2 S.glue.interactionLaw,
      SeedAnchored S parent W ∧ W.nodes = P.nodes.take (i + 1) ++ R ++ [z] ∧
      TypedWord.positions R ++ [z.1] <+: cutRoute h ∧ h.cut.ClosedRight (scale4Position z.1) ∧
      ∃ a, i + 1 ≤ a ∧ a ≤ k ∧ z.1 = pathPos P a ∧ z.2 ≠ (pathNode P a).2) ∨
    ∃ z : Node 2 (GluePort Label), ∃ W : TypedPath 2 S.glue.interactionLaw,
      SeedAnchored S parent W ∧
      W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (fwdShift P i j) R ++ [z] ∧
      TypedWord.positions R ++ [Position.translate (backShift P i j) z.1] <+: cutRoute h ∧
      h.cutD.ClosedRight (scale4Position z.1) ∧
      ∃ b, j + 1 ≤ b ∧ b ≤ k ∧ z.1 = pathPos P b ∧ z.2 ≠ (pathNode P b).2

end Witness

section Main

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Main

end TwoWay

end MRW20

end Tile


