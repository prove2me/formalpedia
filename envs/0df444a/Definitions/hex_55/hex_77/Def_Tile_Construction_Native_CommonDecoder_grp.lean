-- Prove2me | Definitions.hex_55.hex_77.Def_Tile_Construction_Native_CommonDecoder_grp
-- name    : Tile_Construction_Native_CommonDecoder_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:05:24.615828+00:00
-- url     : https://prove2.me/theorems/5577056e-165d-46f7-9096-9cd2f5f98fe2
-- title:
--   Native.CommonDecoder and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Native.SelectStateName`, `Tile.Construction.Native.CommonDecoder`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SelectStateName.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/CommonDecoder.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_68.hex_67.Def_Tile_Construction_Frames_FrozenBgateSides_grp
import Definitions.hex_7e.hex_d2.Def_Tile_Construction_Race_Generated
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Aesop.Search.Queue
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

-- source: Tile.Construction.Native.SelectStateName
section

set_option autoImplicit false

namespace Tile.Construction.Native.CommonSelectSourceDecoder

/-- Source CBP state names, independent of their generated numeric indices. -/
inductive StateName where
  | q (n : Nat)
  | sel | al | pa | out

/-- The exact source spelling of a SELECT station state. -/
def StateName.text : StateName → String
  | .q n => "q" ++ toString n
  | .sel => "H.sel" | .al => "H.al" | .pa => "H.pa" | .out => "H.out"

end Tile.Construction.Native.CommonSelectSourceDecoder



end

-- source: Tile.Construction.Native.CommonDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Native.CommonDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace RaceClaimSource

/-- The two live port roles of the source WIN_CLAIM constructor. -/
inductive Port where
  | incoming
  | launch
  deriving DecidableEq

def stem : Port → String
  | .incoming => "c43-r1-R5-centre-port[]"
  | .launch => "c43-r1-win-climb[in]"

def sideTag (side : Fin 4) : String := "#side" ++ toString side.val

def spell (side : Fin 4) (port : Port) : String :=
  stem port ++ sideTag side

end RaceClaimSource

namespace RaceClaimSyntax

/-- Membership in the source grammar for one side: either claim-port stem,
followed by its side tag and one optional installed-frame suffix. -/
def labelHasSide (side : Fin 4) (s : String) : Bool :=
  ["", "@F1", "@F2", "@F3"].any fun suffix =>
    s == RaceClaimSource.spell side .incoming ++ suffix ||
    s == RaceClaimSource.spell side .launch ++ suffix

/-- Parse the semantic side from the source claim grammar, including optional
outer frame suffixes. No inventory or native label dictionary is consulted. -/
def sideOfLabel (s : String) : Option (Fin 4) :=
  if labelHasSide 0 s then some 0
  else if labelHasSide 1 s then some 1
  else if labelHasSide 2 s then some 2
  else if labelHasSide 3 s then some 3
  else none

/-- A claim label of source side `side` carrying the suffix of installed frame `frame`. -/
def labelAt (side frame : Fin 4) (s : String) : Bool :=
  s == RaceClaimSource.spell side .incoming ++ Tile.Construction.Frames.Frozen.suffix frame ||
    s == RaceClaimSource.spell side .launch ++ Tile.Construction.Frames.Frozen.suffix frame

/-- The installed frame of a claim label of source side `side`. -/
def frameOfLabel (side : Fin 4) (s : String) : Option (Fin 4) :=
  if labelAt side 0 s then some 0
  else if labelAt side 1 s then some 1
  else if labelAt side 2 s then some 2
  else if labelAt side 3 s then some 3
  else none

/-- **The physical gate of a claim label**: the source side turned by the installed frame,
`frame + side`. The framed claim `Tile.Construction.Frames.Frozen.tile frame (claimTile side)` is
the source claim turned first by `side` and then by `frame`, so its incoming face points along gate
`frame + side`; the SELECT stations it gates are `D.station (frame + side)` (station frame `rotQn
d`). -/
def gateOfLabel (s : String) : Option (Fin 4) :=
  (sideOfLabel s).bind fun side => (frameOfLabel side s).map (· + side)

end RaceClaimSyntax

/-- **The side a centre tile gates**: the physical gate `frame + side` read from the claim launch
face (the source side tag and the installed frame suffix). Reading only the source side tag
(`sideOfLabel`) is off by the frame: at frame `2` the winner on receiving side `s` writes the
stations of side `opp s` (`R5SideMismatch`). -/
def sideOf (τ : PhysicalTile 3 String) : Option (Fin 4) :=
  (τ Tile.Construction.Race.Generated.zp).bind RaceClaimSyntax.gateOfLabel

end Tile.Construction.Native.CommonDecoder



end


