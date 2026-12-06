-- Prove2me | Definitions.hex_ce.hex_d8.Def_Tile_Construction_Prefix_Lo3PrefixEven
-- name    : Tile_Construction_Prefix_Lo3PrefixEven
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:18:43.496849+00:00
-- url     : https://prove2.me/theorems/ced811cf-cd51-4e18-a0e1-491f13aa7f4d
-- title:
--   Tile.Construction.Prefix.Lo3PrefixEven
-- statement:
--   Source-primary Q6E. The source union has the direct-even station, the retained.
--
--   Definition layer of module `Tile.Construction.Prefix.Lo3PrefixEven` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Lo3PrefixEven.lean

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp
import Init.Core
import Init.Data.Char.Basic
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
import Init.Prelude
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
import Mathlib.Computability.Primrec.List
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Lo3PrefixEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Even seal namespace, preserving the two external source seams. -/
def sealSpell : Tile.Construction.Prefix.SealLN.Port → String
  | .edge p i => "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName p ++ "," ++ toString i ++ "]]"
  | .forkIn => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
  | .continuePort => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
  | .stopPort => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
  | .originalReset => Tile.Construction.Prefix.Stitch.resetEntry
  | .directReturn => Tile.Construction.Prefix.Stitch.returnExit
  | .launch => Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo true .head 3))

/-- Retained source seal roles: cap suffix, west path, head prefix and fork.
The replaced cap entry at14 is owned by Q6ESTITCH, so this suffix starts at15. -/
inductive SealRole where
  | cap (i : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 15))
  | west (i : Fin (Tile.Construction.Prefix.SealLN.points .west).length)
  | head (i : Fin ((Tile.Construction.Prefix.SealLN.points .head).length - 1))
  | fork
  deriving DecidableEq, Fintype

/-- The unmodified source serial constructor at each retained role. -/
def sealTypedFaces : SealRole → PhysicalTile 3 Tile.Construction.Prefix.SealLN.Port
  | .cap i => Tile.Construction.Prefix.SealLN.serialTile .cap
      ⟨i.val + 15, by have := i.isLt; omega⟩
  | .west i => Tile.Construction.Prefix.SealLN.serialTile .west i
  | .head i => Tile.Construction.Prefix.SealLN.serialTile .head
      ⟨i.val, by have := i.isLt; omega⟩
  | .fork => Tile.Construction.Prefix.SealLN.forkTile

/-- Physical rendering of the retained seal source grammar. -/
def sealFamily : Tile.Construction.Family.Family String where
  Index := SealRole
  gen := fun r d => (sealTypedFaces r d).map sealSpell

/-- Complete source-role union before framing. Shared PROBE roles retain their
side-zero fork repair and exclude the obsolete terminal bridge. -/
def sourceBase : Tile.Construction.Family.Family String :=
  Tile.Construction.Prefix.EvenStation.family.union (sealFamily.union
    (Tile.Construction.FrameZero.Probe.stationFamily.union
        Tile.Construction.FrameZero.Probe.resetFamily))

/-- Source-primary Q6E under the ordinary frame action. -/
def sourceFamily (j : Fin 4) : Tile.Construction.Family.Family String :=
    Tile.Construction.Frames.Frozen.family j sourceBase

open Tile.Construction.Prefix.Transition Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

end Tile.Construction.Prefix.Lo3PrefixEven


