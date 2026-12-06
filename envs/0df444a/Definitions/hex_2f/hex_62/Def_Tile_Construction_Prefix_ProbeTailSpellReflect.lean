-- Prove2me | Definitions.hex_2f.hex_62.Def_Tile_Construction_Prefix_ProbeTailSpellReflect
-- name    : Tile_Construction_Prefix_ProbeTailSpellReflect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:01:57.261254+00:00
-- url     : https://prove2.me/theorems/2f62a563-d16b-458d-85c0-cd64295ba104
-- title:
--   Tile.Construction.Prefix.ProbeTailSpellReflect
-- statement:
--   Unconditional PROBE label spelling reflection.
--
--   Definition layer of module `Tile.Construction.Prefix.ProbeTailSpellReflect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailSpellReflect.lean

import Definitions.hex_df.hex_b7.Def_Tile_Construction_Family_ApexSeamF0GuideFree_grp
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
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
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflect

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Family.OwnedSpellInjFields (nth)

/-- Key of a guide-port spelling: `c43-r1-edge[` at position 7, `in`/`fork` at 13. -/
def guideKey (l : List Char) : Nat :=
  if nth l 7 = 'e' then 1 else if nth l 13 = 'i' then 0 else 2

def guideIdx : GuidePort → Nat
  | .entrance => 0
  | .edge _ => 1
  | .fork => 2

/-- The literal head determines the outer constructor; both guide heads share key 1. -/
def labelKey (l : List Char) : Nat :=
  if nth l 7 = 'n' then 0 else if nth l 7 = 'r' then 2 else 1

def labelIdx : Label → Nat
  | .north _ => 0 | .guide _ _ _ => 1 | .resetStart _ _ => 2

end Tile.Construction.Prefix.ProbeTailSpellReflect


