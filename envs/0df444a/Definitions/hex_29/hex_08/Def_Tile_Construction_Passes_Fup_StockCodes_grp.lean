-- Prove2me | Definitions.hex_29.hex_08.Def_Tile_Construction_Passes_Fup_StockCodes_grp
-- name    : Tile_Construction_Passes_Fup_StockCodes_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:22:35.610411+00:00
-- url     : https://prove2.me/theorems/290886c4-c6cf-4ecb-aeed-db2a33976278
-- title:
--   Passes.Fup.StockCodes and 11 more modules
-- statement:
--   Definition layer of 12 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Tdm.LabelDir`, `Tile.Construction.Passes.Tdn.StationOrient`, `Tile.Construction.Passes.Tdm.RouteRef`, `Tile.Construction.Passes.Tdn.RouteOrient`, `Tile.Construction.Passes.Cbp.FupLaunch`, `Tile.Construction.Passes.Tdm.ComponentOrient`, `Tile.Construction.Passes.Tdn.ComponentOrient`, `Tile.Construction.Passes.Out.Data`, `Tile.Construction.Passes.Fan.OutGateString`, `Tile.Construction.Passes.Lift.ElbowRows`, `Tile.Construction.Passes.Fup.RestrictPhysicalCore`, `Tile.Construction.Passes.Fup.StockCodes`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/LabelDir.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/StationOrient.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/RouteRef.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/RouteOrient.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/FupLaunch.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/ComponentOrient.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/ComponentOrient.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/Data.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OutGateString.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/ElbowRows.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/RestrictPhysicalCore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/StockCodes.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9e.hex_8d.Def_Tile_Construction_Odd_PaintBoundary
import Definitions.hex_b8.hex_bc.Def_Tile_Construction_Passes_Fup_StockBase
import Definitions.hex_3d.hex_c1.Def_Tile_Construction_Passes_Fup_RestrictCodeCore
import Definitions.hex_cb.hex_33.Def_Tile_Construction_Passes_Tdn_RouteJ
import Definitions.hex_99.hex_2a.Def_Tile_Construction_Probe_SpellFaithful3_grp
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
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
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.Tauto

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN)

/-- The TDM spelling of a TDN-reference station label. -/
def spellGM (jm : Pass) (μ : Mode) : GLab → String
  | .rdr _ p l => spellM jm μ p false l
  | .prv _ p b l => spellM jm μ p b l

/-- The label with its TDN pass replaced. -/
def setP (j : Tile.Construction.Passes.Tdn.Core.Pass) : GLab → GLab
  | .rdr _ p l => .rdr j p l
  | .prv _ p b l => .prv j p b l

/-- `L` is a TDM station label received on `d`. -/
def RecvM (L : String) (d : Direction 3) : Prop :=
  ∃ (jm : Pass) (μ : Mode) (γ : GLab), CanonN γ = true ∧ spellGM jm μ γ = L ∧ dirG γ = d

end Tile.Construction.Passes.Tdm.LabelDir



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab LL guidePieceL forkTileL MoveL)

/-- The String tile of a TDN station entry. -/
def strTile (j : Pass) (p b : Bool) (en : Ent) : PhysicalTile 3 String :=
  relabel (spellN j p b) en.t

/-- `L` is a TDN station label received on `d`. -/
def RecvN (L : String) (d : Direction 3) : Prop :=
  ∃ γ, Tile.Construction.Probe.SpellFaithful3.CanonN γ = true ∧ spellG γ = L ∧ dirG γ = d

end Tile.Construction.Passes.Tdn.StationOrient



end

-- source: Tile.Construction.Passes.Tdm.RouteRef
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tailForkTileR westTileR middleForkTileR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR roleTileU roleTileL baseTileL bridgeRoleL tailTileL lowerTileL headTileL clearAndSetL tile2R crossedL)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

/-- The TDM source spelling of a route label of pass `j`, mode `μ`, parity `p`. -/
def spellTM (j : Pass) (μ : Mode) (p : Bool) : LR → String
  | .resetStart => Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p
  | .tailEdge i => Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j μ p i
  | .tailFork => Tile.Construction.Passes.Tdm.RouteFamily.tailFork j μ p
  | .lowerStart f => Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j μ p f
  | .lowerEdge f i => Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j μ p f i
  | .westIn => Tile.Construction.Passes.Tdm.RouteFamily.westIn j μ p
  | .westEdge i => Tile.Construction.Passes.Tdm.RouteFamily.westEdge j μ p i
  | .westArrive => Tile.Construction.Passes.Tdm.RouteFamily.westArrive j μ p
  | .upperStart => Tile.Construction.Passes.Tdm.RouteFamily.upperStart j μ p
  | .headEdge i => Tile.Construction.Passes.Tdm.RouteFamily.headEdge j μ p i
  | .launch => Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (spellTM j μ p l) k
  | .missing => "<missing-crossing>"

/-- The String tile of a block entry in the TDM context `(j, μ, p)`. -/
def rTileM (j : Pass) (μ : Mode) (p : Bool) (en : EntR) : PhysicalTile 3 String :=
  relabel (spellTM j μ p) en.t

/-- `L` is a TDM route label received on `d`. -/
def RecvTMR (L : String) (d : Direction 3) : Prop :=
  ∃ (j : Pass) (μ : Mode) (p : Bool) (en : EntR), en ∈ allE ∧
    spellTM j μ p (inLabR en) = L ∧ en.ind = d

end Tile.Construction.Passes.Tdm.RouteRef



end

-- source: Tile.Construction.Passes.Tdn.RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

/-- The String tile of a TDN route block entry in the context `(j, p)`. -/
def rTile (j : Pass) (p : Bool) (en : EntR) : PhysicalTile 3 String := relabel (spellT j p) en.t

/-- `L` is a TDN route label received on `d`. -/
def RecvTR (L : String) (d : Direction 3) : Prop :=
  ∃ (j : Pass) (p : Bool) (en : EntR), en ∈ allE ∧ spellT j p (inLabR en) = L ∧ en.ind = d

end Tile.Construction.Passes.Tdn.RouteOrient



end

-- source: Tile.Construction.Passes.Cbp.FupLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupLaunch

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

abbrev zm : Direction 3 := ⟨2, .negative⟩

abbrev zp : Direction 3 := ⟨2, .positive⟩

/-- The source index of the `fup` head-50 cell of parity `parity`. -/
def launchIndex (parity : Bool) : Tile.Construction.Family.SelectKeyedRoute.Index :=
  ⟨parity, .fup, .head 50⟩

/-- The installed CBP launch tile of the keyed route with key `fup`. -/
def launchTile (side : Fin 4) (parity : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (Tile.Construction.Family.SelectKeyedRoute.sourceTile side (launchIndex parity))

/-- The CBP frame turn. -/
abbrev σ (side : Fin 4) : Direction 3 ≃ Direction 3 :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)

/-- The FUP label of the launch: `434` (even route) or `3` (odd route). -/
def launchCode (parity : Bool) : Fin 7888 :=
  if parity then ⟨3, by decide⟩ else ⟨434, by decide⟩

end Tile.Construction.Passes.Cbp.FupLaunch



end

-- source: Tile.Construction.Passes.Tdm.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

def delayBase (p : Bool) : String :=
  Tile.Construction.Passes.Delay.NorthSpelling.portSpell
    (.lo (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p))
        Tile.Construction.Passes.Delay.Control.initial 3)

def RecvTdm (L : String) (d : Direction 3) : Prop := RecvM L d ∨ RecvTMR L d

end Tile.Construction.Passes.Tdm.ComponentOrient



end

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR)

/-- `L` is a TDN label received on `d`. -/
def RecvTdn (L : String) (d : Direction 3) : Prop := RecvN L d ∨ RecvTR L d

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Passes.Out.Data
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

/-- Installed odd stations use the elbowed data, including its actual
slots.  OUT and the receiver's SELECT/ALIGN/PACE vocabulary share this
evaluator; their distinct source traces are not identified. -/
def cbpData (side : Fin 4) (odd : Bool) : Tile.Construction.Select.Select.Data :=
  if odd then (Tile.Construction.Family.Select.oddData side).elbow else
                  Tile.Construction.Family.Select.evenData side

end Tile.Construction.Passes.Out.OutgoingSource



end

-- source: Tile.Construction.Passes.Fan.OutGateString
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutGateString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.String

def installedGate (side : Fin 4) (p : Parity) (k : Bay) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (outerFrame side)
    (GlueLift.liftTile (labelName side) (gateTile p k))

def sourceLauncher (side : Fin 4) (q : Parity) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (outerFrame side)
    (GlueLift.liftTile (labelName side) (bfLauncherTile q))

/-- The OUT first LU in the side's native BF data; the odd station uses the
source's elbowed stock, which keeps this LU tile. -/
def nativeOutLU (side : Fin 4) (q : Bool) :
    Tile.Construction.Select.Select.PTile :=
  if q then (Tile.Construction.Family.Select.oddData side).elbow.luTile 1
  else (Tile.Construction.Family.Select.evenData side).luTile 1

def taggedOutLU (side : Fin 4) (q : Bool) : PhysicalTile 3 (Bool ×
    Tile.Construction.Select.Select.Label) :=
  GlueLift.liftTile (fun l => (q, l)) (nativeOutLU side q)

/-- The actual recipe-framed, source-spelled BF OUT first LU. -/
def installedOutLU (side : Fin 4) (q : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side) (taggedOutLU side q))

end Tile.Construction.Passes.Fan.OutGateString



end

-- source: Tile.Construction.Passes.Lift.ElbowRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ElbowRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Construction.Odd.PaintBoundary (correctedOddData)

noncomputable section

def sourceData (side : Fin 4) (odd : Bool) : Data :=
  if odd then correctedOddData side else Tile.Construction.Family.Select.evenData side

def sourceString (side : Fin 4) (odd : Bool) (t : PTile) :
    PhysicalTile 3 String :=
  GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side)
    (GlueLift.liftTile (fun l => (odd, l)) t)

def render (side : Fin 4) (odd : Bool) (t : PTile) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (sourceString side odd t)

end

end Tile.Construction.Passes.Lift.ElbowRows



end

-- source: Tile.Construction.Passes.Fup.RestrictPhysicalCore
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictPhysicalCore

open Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RestrictCodeCore

/-- Recover the six numeric face codes through the actual physical tile ABI. -/
def codesOfPhysical (t : PhysicalTile) : TileRow :=
  ⟨faceCode (t xm), faceCode (t xp), faceCode (t ym),
    faceCode (t yp), faceCode (t zm), faceCode (t zp)⟩

/-- Every generated code decodes and recovers without overflow. -/
def sourceRowsRecoverB : Bool :=
  tileRows.all fun r => decide (codesOfPhysical r.toPhysical = r)

def physicalAnchor (t : PhysicalTile) : Nat := anchorCode (codesOfPhysical t)

end Tile.Construction.Passes.Fup.RestrictPhysicalCore



end

-- source: Tile.Construction.Passes.Fup.StockCodes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

/-- The face code of stock row `s` in direction `e` (`0` for a blank face or past the end). -/
def fcode (s : ℕ) (e : Direction 3) : ℕ := faceCode (inventoryTileAt s e)

end Tile.Construction.Passes.Fup.RouteShift



end


