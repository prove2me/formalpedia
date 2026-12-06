-- Prove2me | Definitions.hex_d3.hex_70.Def_Tile_Construction_Family_FamiliesSmall
-- name    : Tile_Construction_Family_FamiliesSmall
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:40:46.183409+00:00
-- url     : https://prove2.me/theorems/d370e58f-10a1-46e4-85ab-6316cea0d491
-- title:
--   Tile.Construction.Family.FamiliesSmall
-- statement:
--   Small literal U4 families (U4-LEAN-PLAN.md section 8).
--
--   Definition layer of module `Tile.Construction.Family.FamiliesSmall` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FamiliesSmall.lean

/- GENERATED U4 SMALL-FAMILY DATA. DO NOT EDIT BY HAND. -/

import Definitions.hex_09.hex_d8.Def_Tile_Construction_Family_SeedFrozenRoots_grp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Family.FamiliesSmall

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The string alphabet of these literal families. -/
abbrev Label := String

/-- A literal tile from its six face labels, `xm xp ym yp zm zp` order. -/
def mk (a b c d e f : GluePort Label) : PhysicalTile 3 Label := fun q =>
  if q = xm then a else if q = xp then b else
  if q = ym then c else if q = yp then d else
  if q = zm then e else f

/-- The 74 `LEG` keys (frame 0), literal from the v7f census. -/
def legKeys : List (PhysicalTile 3 Label) := [
  mk none none none none none (some "c43-word-seed-support"),
  mk none none none none (some "c43-word-seed-support") none,
  mk none none none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none none none (some "c43-word-seed-support") none none,
  mk none none none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none none none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") none none none,
  mk none none (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk none none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none none none none,
  mk none (some "c43-word-seed-support") none none none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none none (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") none none,
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none none none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none none none none,
  mk (some "c43-word-seed-support") none none none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none none none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-flow[continue]") none (some "c43-word-flow[final]") (some "c43-word-seed-support") none,
  mk (some "c43-word-flow[continue]") none (some "c43-word-branch[0]") (some "c43-word-branch[1]") none none,
  mk none (some "c43-word-arm[0]") none (some "c43-word-branch[0]") none none,
  mk none (some "c43-word-arm[1]") (some "c43-word-branch[1]") none none none,
  mk (some "c43-word-arm[0]") none none (some "c43-word-join[0]") none none,
  mk (some "c43-word-arm[1]") none (some "c43-word-join[1]") none none none,
  mk none (some "c43-word-done[0]") (some "c43-word-join[0]") none none none,
  mk none (some "c43-word-done[1]") none (some "c43-word-join[1]") none none,
  mk (some "c43-word-done[0]") (some "c43-word-flow[continue]") none (some "c43-word-flow[final]") none none,
  mk (some "c43-word-done[1]") (some "c43-word-flow[continue]") none (some "c43-word-flow[final]") none none,
  mk none (some "c43-word-gate[predecessor]") (some "c43-word-flow[final]") none none none
]

/-- **`LEG` as a `Family`.** -/
def legFamily : Family Label := Tile.Construction.Family.Family.ofList legKeys

/-- The 2 `Q6D` keys (frame 0; the odd/even `R1_LU` landing pair), literal
from the v7f census. -/
def q6dKeys : List (PhysicalTile 3 Label) := [
  mk none (some "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]") none none (some "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,3]]]") none,
  mk none (some "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,0]]]") none none (some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]") none
]

/-- **`Q6D` as a `Family`.** -/
def q6dFamily : Family Label := Tile.Construction.Family.Family.ofList q6dKeys

/-- The single `BGATE_F0` key: `RetBgateSeam.gateTile`'s D-route gate,
receiving the plain (untagged) CD′ gate glue `c43-r1-RET:ret[D,gate]` on
`ym`. -/
def bgateKey : PhysicalTile 3 Label := mk none none none (some "c43-r1-RET:ret[D,gate]") none (some "c43-r1-BF0:north[north17[base,lo[e,e:kH.sel,3]]]")

/-- **`BGATE` (frame 0) as a `Family`.** -/
def bgateFamily : Family Label := Tile.Construction.Family.Family.ofList [bgateKey]

end Tile.Construction.Family.FamiliesSmall


