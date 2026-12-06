-- Prove2me | Definitions.hex_92.hex_9d.Def_Tile_Construction_Passes_Fup_String
-- name    : Tile_Construction_Passes_Fup_String
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:25:50.342032+00:00
-- url     : https://prove2.me/theorems/929d294d-36b9-478a-a216-e760960e43a1
-- title:
--   Tile.Construction.Passes.Fup.String
-- statement:
--   The side-specific FUP source spelling, followed by the source's outer.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.String` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/String.lean

import Definitions.hex_4c.hex_dc.Def_Tile_Construction_Passes_Fup_Restrict
import Definitions.hex_d4.hex_77.Def_Tile_Construction_Passes_Fup_G4Spell
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Nat.Lemmas
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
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
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.String

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.G4Spell (tailG)

def sideText (side : Fin 4) : String := toString side.val

def fupPrefix (side : Fin 4) : String := "c43-r1-FUP" ++ sideText side ++ ":"

def fanPrefix (side : Fin 4) : String := "c43-r1-FAN" ++ sideText side ++ ":"

def fanEven (side : Fin 4) : String :=
  fanPrefix side ++ "north[north17[base,lo[e,e:kFAN" ++ sideText side ++ ".14,3]]]"

def fanOdd (side : Fin 4) : String :=
  fanPrefix side ++ "north[north17[base,lo[o,o:kFAN" ++ sideText side ++ ".14,3]]]"

/-- All ordinary source labels take the FUP namespace.  Exactly the two
FAN launch faces retain their FAN namespace, as in `fup_iface`. -/
def labelName (side : Fin 4) (i : Fin 7888) : String :=
  if i.val = 7884 then fanEven side
  else if i.val = 7885 then fanOdd side
  else fupPrefix side ++ tailG i

/-- The source builds each side before rotating it into its U4 placement. -/
def sourceFamily (side : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Passes.Fup.Restrict.fupFamily.map (GlueLift.liftTile (labelName side))

def outerFrame (side : Fin 4) : Fin 4 :=
  ⟨(4 - side.val) % 4, Nat.mod_lt _ (by decide)⟩

def family (side : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family (outerFrame side) (sourceFamily side)

end Tile.Construction.Passes.Fup.String


