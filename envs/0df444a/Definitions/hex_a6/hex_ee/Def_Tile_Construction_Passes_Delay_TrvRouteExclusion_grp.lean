-- Prove2me | Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
-- name    : Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:58:14.020581+00:00
-- url     : https://prove2.me/theorems/a6ee480f-a29e-4208-b415-42264e1fd60f
-- title:
--   Passes.Delay.TrvRouteExclusion and 54 more modules
-- statement:
--   Definition layer of 55 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Fan.ReleaseExclusion`, `Tile.Construction.Passes.Fan.StoreNorthEntryExclusion`, `Tile.Construction.Passes.Fan.ExcursionReceivers`, `Tile.Construction.Passes.Fan.StationRoute`, `Tile.Construction.Passes.Fan.StoreReceivers`, `Tile.Construction.Passes.Fan.OpenFaces`, `Tile.Construction.Passes.Fan.DriverRoute`, `Tile.Construction.Passes.Fan.ReturnBridgeExclusion`, `Tile.Construction.Passes.Fan.ExcursionExclusion`, `Tile.Construction.Passes.Fan.ExcursionEntranceExclusion`, `Tile.Construction.Passes.Fan.NoGateWire`, `Tile.Construction.Passes.Fan.RouteComposition`, `Tile.Construction.Passes.Follow`, `Tile.Construction.Passes.Shift`, `Tile.Construction.Passes.Delay.ReaderReceivers`, `Tile.Construction.Passes.Delay.FrameExclusion`, `Tile.Construction.Passes.Delay.StoreReceivers`, `Tile.Construction.Passes.Delay.ExitReceivers`, `Tile.Construction.Passes.Delay.StationExclusion`, `Tile.Construction.Passes.Delay.FaceSupport`, `Tile.Construction.Passes.Delay.ResetSupport`, `Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields`, `Tile.Construction.Passes.Lift.SpellChars`, `Tile.Construction.Passes.Fan.StoreStart`, `Tile.Construction.Passes.Fan.ReturnInternal`, `Tile.Construction.Passes.Fan.StoreBridgeReceivers`, `Tile.Construction.Passes.Fan.ExcursionExit`, `Tile.Construction.Passes.Fan.Positions`, `Tile.Construction.Passes.Fan.TerminalTailReceivers`, `Tile.Construction.Passes.Fan.ReaderRoute`, `Tile.Construction.Passes.Delay.StagePrefixBoundary`, `Tile.Construction.Passes.Fan.ReturnBridgeReceivers`, `Tile.Construction.Passes.Fan.TerminalFirstReceivers`, `Tile.Construction.Passes.Delay.PrefixAdjacency`, `Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers`, `Tile.Construction.Passes.Fan.TerminalSecondReceivers`, `Tile.Construction.Passes.Fan.SpellWord`, `Tile.Construction.Passes.Delay.StoreNorth`, `Tile.Construction.Passes.Delay.ReaderRoute`, `Tile.Construction.Passes.Cbp.DescriptorFacts`, `Tile.Construction.Passes.Cbp.RawBase`, `Tile.Construction.Passes.Fan.ReturnRoute`, `Tile.Construction.Passes.Fan.ReturnLoEntry`, `Tile.Construction.Passes.Fan.ExcursionRoute`, `Tile.Construction.Passes.Fan.ExcursionEntrance`, `Tile.Construction.Passes.Fan.ReaderExclusion`, `Tile.Construction.Passes.Fan.ReaderJoint`, `Tile.Construction.Passes.Fan.ReturnBridge`, `Tile.Construction.Passes.Lift.PolylineShear`, `Tile.Construction.Passes.Delay.StorePrefix`, `Tile.Construction.Passes.Fan.ExcursionCompose`, `Tile.Construction.Passes.Fan.ReturnCompose`, `Tile.Construction.Passes.Fan.StationCompose`, `Tile.Construction.Passes.Fan.GuideCompose`, `Tile.Construction.Passes.Delay.TrvRouteExclusion`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ReleaseExclusion.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/StoreNorthEntryExclusion.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ExcursionReceivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/StationRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/StoreReceivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OpenFaces.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/DriverRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ReturnBridgeExclusion.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ExcursionExclusion.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ExcursionEntranceExclusion.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/NoGateWire.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/RouteComposition.lean and 43 more modules

import Definitions.hex_df.hex_b7.Def_Tile_Construction_Family_ApexSeamF0GuideFree_grp
import Definitions.hex_94.hex_3f.Def_Tile_Construction_Labels_LabelOwnershipR1Gates_grp
import Definitions.hex_e6.hex_b3.Def_Tile_Construction_Passes_Driver
import Definitions.hex_39.hex_4c.Def_Tile_Construction_Passes_Delay_Spelling
import Definitions.hex_8c.hex_22.Def_Tile_Construction_Travel_TrvRoute
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.Util
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Lean
import Mathlib.Data.List.Chain
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Nat.Lemmas
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.String.Basic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Internal.Linear
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Vector.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.WFExtrinsicFix
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result

-- source: Tile.Construction.Passes.Fan.ReleaseExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

def NoRoute (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (w : RoutePort), t e ≠ some (.route q w)

end Tile.Construction.Passes.Fan.ReleaseExclusion



end

-- source: Tile.Construction.Passes.Fan.StoreNorthEntryExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreNorthEntryExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

/-- No source north-run labels occur on these non-store constructors. -/
def NoNorth (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (tr : Transition) (k : Nat),
    t e ≠ some (.north (.northPath tr k))

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

end Tile.Construction.Passes.Fan.StoreNorthEntryExclusion



end

-- source: Tile.Construction.Passes.Fan.ExcursionReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

/-- The entrance is edge zero and the exit follows the final vertex. -/
def portCode (n : Nat) : ExcursionPort → Nat
  | .entrance => 0 | .edge i => i + 1 | .exit => n

end Tile.Construction.Passes.Fan.ExcursionReceivers



end

-- source: Tile.Construction.Passes.Fan.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- A tile does not receive the terminal guide port on its west face. -/
def NoGuideForkXm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t xm ≠ some (.guide p s .fork)

end Tile.Construction.Passes.Fan.StationRoute



end

-- source: Tile.Construction.Passes.Fan.StoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- Absence of every store-entry port from every physical face. -/
def NoSA (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (s : State) (b : Bool), t e ≠ some (.north (.sa p s b))

end Tile.Construction.Passes.Fan.StoreReceivers



end

-- source: Tile.Construction.Passes.Fan.OpenFaces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OpenFaces

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

/-- Source constructors shared with the FUP entry or BF release interface.
All other source station labels belong to FAN's private semantic alphabet. -/
def SharedStationLabel : Label → Prop
  | .north (.lo _ .header 3) => True
  | .bfLaunch _ => True
  | .bfReaderStart _ => True
  | _ => False

def FanStationPrivate (g : Label) : Prop := ¬ SharedStationLabel g

def PrivateTile (t : PhysicalTile 3 Label) : Prop :=
  ∀ e g, t e = some g → FanStationPrivate g

end Tile.Construction.Passes.Fan.OpenFaces



end

-- source: Tile.Construction.Passes.Fan.DriverRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.DriverRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StationRoute

def extraGuard (s : State) (b final : Bool) : Finset (Position 3) :=
  if final then {pos 31 1 1}
  else if nextState s b = .done then {pos 31 2 0} else ∅

end Tile.Construction.Passes.Fan.DriverRoute



end

-- source: Tile.Construction.Passes.Fan.ReturnBridgeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnBridgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

def NoBridgeOne (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) (k : Bool), t e ≠
      some (.north (.bridge (transition q st bit) 1 k))

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

end Tile.Construction.Passes.Fan.ReturnBridgeExclusion



end

-- source: Tile.Construction.Passes.Fan.ExcursionExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

def NoExcEdge (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) (k : Nat), t e ≠
      some (.excursion q st bit (.edge k))

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

end Tile.Construction.Passes.Fan.ExcursionExclusion



end

-- source: Tile.Construction.Passes.Fan.ExcursionEntranceExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionEntranceExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

def NoExcEntrance (t : PhysicalTile 3 Label) : Prop :=
  ∀ (q : Parity) (st : State) (bit : Bool), t zp ≠ some (.excursion q st bit .entrance)

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

end Tile.Construction.Passes.Fan.ExcursionEntranceExclusion



end

-- source: Tile.Construction.Passes.Fan.NoGateWire
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.NoGateWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

def NoGateWire (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (w : Bay), t e ≠ some (.gateWire q w)

end Tile.Construction.Passes.Fan.NoGateWire



end

-- source: Tile.Construction.Passes.Fan.RouteComposition
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.RouteComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

/-- Occupied prefix after every move in a component has been placed. -/
def occupiedAfter (A : Finset (Position 3)) (moves : List (PhysicalMove 3 Label)) :
    Finset (Position 3) := moves.foldl (fun acc m => insert m.1 acc) A

end Tile.Construction.Passes.Fan.RouteComposition



end

-- source: Tile.Construction.Passes.Follow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

/-- The ordered separation obligations needed only for distinct pass positions.
No routing or tile-system certificate is needed for this property. -/
structure NodupObligations where
  follows : D.State → Bool → D.State → Prop
  follows_step : ∀ s b, follows s b (D.step s b)
  follows_closed : ∀ s b t b', follows s b t → follows s b (D.step t b')
  nodup : ∀ s b final, (final = true → D.live s b = true) →
    ((D.template s b ++ [D.exit s b final]).map Prod.fst).Nodup
  separated : ∀ j, 1 ≤ j → ∀ s b s' b', follows s b s' →
    ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
      Position.translate (D.origin j) q.1 ≠ q'.1

variable {D}

variable (D)

variable {D}

variable (D)

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Passes.Shift
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_comm (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate v (Position.translate u p) := by
  funext i
  simp only [Position.translate_apply]
  ring

theorem translateMove_comm (u v : Position d) (m : PhysicalMove d Label) :
    translateMove u (translateMove v m) = translateMove v (translateMove u m) := by
  simp [translateMove, translate_comm]

namespace Driver

variable (D : Driver d Label)

/-- **The driver `D` placed at offset `v`.** -/
def offset (v : Position d) : Driver d Label where
  State := D.State
  step := D.step
  shift := D.shift
  template := fun s b => (D.template s b).map (translateMove v)
  first := fun s b => translateMove v (D.first s b)
  exit := fun s b final => translateMove v (D.exit s b final)
  carried := fun s b final => (D.carried s b final).image (Position.translate v)
  parent := fun s b final => (D.parent s b final).image (Position.translate v)
  live := D.live

variable {D}

/-- The station origins of a translated driver are those of the driver. -/
theorem offset_origin (v : Position d) (k : ℕ) : (D.offset v).origin k = D.origin k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show Position.translate D.shift ((D.offset v).origin k) =
          Position.translate D.shift (D.origin k)
      rw [ih]

theorem offset_placed (v : Position d) (s : D.State) (b : Bool) (k : ℕ) :
    (D.offset v).placed s b k = (D.placed s b k).map (translateMove v) := by
  show ((D.template s b).map (translateMove v)).map (translateMove ((D.offset v).origin k)) =
    ((D.template s b).map (translateMove (D.origin k))).map (translateMove v)
  rw [offset_origin, List.map_map, List.map_map]
  apply List.map_congr_left
  intro m _
  exact translateMove_comm _ _ _

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Passes.Delay.ReaderReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReaderReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

/-- Labels internal to the reader chain. SA is excluded because the store
receives it; LO is excluded because the return path produces it. -/
def isReaderLabel : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.ln ..) | .north _ (.bi ..) | .north _ (.cp ..)
  | .north _ (.branch ..) | .north _ (.q ..) | .north _ (.d ..) => true
  | _ => false

/-- A non-reader source piece has no reader-internal label on any face. -/
def NoReader (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isReaderLabel g = true → t e ≠ some g

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.Inventory

end Tile.Construction.Passes.Delay.ReaderReceivers



end

-- source: Tile.Construction.Passes.Delay.FrameExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FrameExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.WestSpelling

inductive InternalReceiverQuery : Direction 3 → Label → Prop where
  | north (e : Direction 3) (μ : Mode) (p : NorthPort) :
      InternalReceiverQuery e (.north μ p)
  | guide (e : Direction 3) (μ : Mode) (p : Parity)
      (s : DState) (port : GuidePort) :
      InternalReceiverQuery e (.guide μ p s port)
  | resetStart (e : Direction 3) (μ : Mode) (p : Parity)
      (token : ResetToken) :
      InternalReceiverQuery e (.resetStart μ p token)
  | west (e : Direction 3)
      (g : Tile.Construction.Passes.Delay.West.WestLabel) :
      InternalReceiverQuery e (.west g)
  | route (e : Direction 3) (μ : Mode) (p : Parity)
      (k : DKey) (port : RoutePort) :
      InternalReceiverQuery e (.route μ p k port)

end Tile.Construction.Passes.Delay.FrameExclusion



end

-- source: Tile.Construction.Passes.Delay.StoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

/-- The reader-to-store source wire. -/
def isSALabel : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.sa ..) => true
  | _ => false

/-- A source piece without the store-entry wire on any face. -/
def NoSA (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isSALabel g = true → t e ≠ some g

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.Inventory

end Tile.Construction.Passes.Delay.StoreReceivers



end

-- source: Tile.Construction.Passes.Delay.ExitReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ExitReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

/-- Wires used by either station exit: next-reader launch or keyed reset start. -/
def isExitWire : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.lo _ _ 3) | .resetStart .. => true
  | _ => false

def NoExitWire (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isExitWire g = true → t e ≠ some g

end Tile.Construction.Passes.Delay.ExitReceivers



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

/-- Labels excluded by all station constructors, including the unused excursion
constructor. Operational route and gate cases support receiver separation. -/
inductive ForbiddenLabel where
  | west (w : Tile.Construction.Passes.Delay.West.WestLabel)
  | route (μ : Mode) (p : Parity) (k : DKey) (port : RoutePort)
  | gate (μ : Mode) (p : Parity)
  | excursion (μ : Mode) (p : Parity) (k : DKey) (port : ExcursionPort)

def forbiddenLabel : ForbiddenLabel → Tile.Construction.Passes.Delay.Core.Label
  | .west w => .west w
  | .route μ p k port => .route μ p k port
  | .gate μ p => .gate μ p
  | .excursion μ p k port => .excursion μ p k port

def NoForbidden (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (w : ForbiddenLabel), t e ≠ some (forbiddenLabel w)

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Passes.Delay.FaceSupport
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

end Tile.Construction.Passes.Delay.StructuralRouteDomain

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FaceSupport

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

/-- Actual source labels use precisely the six implemented constructor classes. -/
def Implemented : Label → Prop
  | .excursion .. => False
  | _ => True

end Tile.Construction.Passes.Delay.FaceSupport



end

-- source: Tile.Construction.Passes.Delay.ResetSupport
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralResetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.ExitReceivers

def ResetAllowed (k : DKey) : Label → Prop
  | .resetStart _ _ token => token = .live k
  | _ => True

end Tile.Construction.Passes.Delay.StructuralResetLabels



end

-- source: Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Family.OwnedSpellInjFree (Free fldB)

open Tile.Construction.Family.OwnedSpellInjFields (nth)

/-- The constructor is read from the phase letter and the fixed seen-bit position. -/
def nameKey (l : List Char) : Nat :=
  if nth l 7 = 'H' then 0
  else if nth l 7 = 'B' then 1
  else if nth l 7 = 'S' then 2
  else if nth l 7 = 'P' then (if nth l 16 = '0' then 3 else 4)
  else if nth l 7 = 'E' then 5
  else 6

def nameIdx : State → Nat
  | .head => 0 | .bad => 1 | .start _ => 2 | .digits0 _ => 3
  | .digits1 _ _ => 4 | .ending _ _ => 5 | .done _ => 6

/-- Key of a store-edge name, read at positions 1 and 4. -/
def storeKey (l : List Char) : Nat :=
  if nth l 1 = 'b' then 2 else if nth l 4 = 'a' then 0 else 1

def storeIdx : StoreEdge → Nat
  | .saSa2 => 0
  | .saSb => 1
  | .sbSc => 2

/-- Constructor tags of the three reset-start keys. -/
def resetKeyKey (l : List Char) : Nat :=
  if nth l 0 = 'c' then 0 else if nth l 0 = 't' then 1 else 2

def resetKeyIdx : ResetKey → Nat
  | .continueKey => 0 | .terminalKey => 1 | .dormant _ => 2

end Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

def boolChars (b : Bool) : List Char := if b then ['1'] else ['0']

def parityChars (p : Parity) : List Char := if p then ['o'] else ['e']

/-- Decimal digits of a natural number; `toString n` is by definition their string. -/
def natChars (n : Nat) : List Char := Nat.toDigits 10 n

def bitsChars : List Bool → List Char
  | [] => []
  | false :: xs => ['0'] ++ bitsChars xs
  | true :: xs => ['1'] ++ bitsChars xs

def nameChars : State → List Char
  | .head => ['P', 'R', 'O', 'B', 'E', '6', '.', 'H', 'E', 'A', 'D']
  | .bad => ['P', 'R', 'O', 'B', 'E', '6', '.', 'B', 'A', 'D']
  | .start p => ['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1
  | .digits0 p => ['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1
  | .digits1 borrow p =>
      ['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++ bitsChars p.1
  | .ending borrow p =>
      ['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++ bitsChars p.1
  | .done borrow => ['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p']

def stateChars (p : Parity) (s : State) : List Char :=
  parityChars p ++ [':', 'k'] ++ nameChars s

def transitionChars (tr : Transition) : List Char :=
  parityChars tr.parity ++ [','] ++ stateChars tr.parity tr.current ++ [','] ++
    boolChars tr.readBit ++ [','] ++ boolChars tr.writtenBit ++ [','] ++
    stateChars tr.parity tr.next

def northBaseChars (raw : List Char) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ','] ++ raw ++ [']', ']']

def storeEdgeChars : StoreEdge → List Char
  | .saSa2 => ['s', 'a', '-', 's', 'a', '2']
  | .saSb => ['s', 'a', '-', 's', 'b']
  | .sbSc => ['s', 'b', '-', 's', 'c']

def northPortChars : NorthPort → List Char
  | .lo p s n => northBaseChars <|
      ['l', 'o', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        natChars n ++ [']']
  | .ln p s n => northBaseChars <|
      ['l', 'n', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        natChars n.val ++ [']']
  | .bi p s => northBaseChars <|
      ['b', 'i', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [']']
  | .cp p s => northBaseChars <|
      ['c', 'p', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [']']
  | .branch p s b => northBaseChars <|
      ['b', 'r', 'a', 'n', 'c', 'h', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .q p s b => northBaseChars <|
      ['q', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .d p s b => northBaseChars <|
      ['d', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .sa p s b => northBaseChars <|
      ['s', 'a', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .store tr edge => northBaseChars <|
      ['s', 't', 'o', 'r', 'e', '['] ++ transitionChars tr ++ [','] ++ storeEdgeChars edge ++ [']']
  | .northPath tr edge => northBaseChars <|
      ['n', 'p', '['] ++ transitionChars tr ++ [','] ++ natChars edge ++ [']']
  | .evenJog tr edge => northBaseChars <|
      ['e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '['] ++ transitionChars tr ++ [','] ++ natChars edge.val ++ [']']
  | .evenDrop tr edge => northBaseChars <|
      ['e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '['] ++ transitionChars tr ++ [','] ++ natChars edge.val ++ [']']
  | .oddRepair tr edge => northBaseChars <|
      ['o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '['] ++ transitionChars tr ++ [','] ++ natChars edge ++ [']']
  | .returnPath tr edge => northBaseChars <|
      ['r', 'e', 't', 'u', 'r', 'n', '['] ++ transitionChars tr ++ [','] ++ natChars edge ++ [']']
  | .bridge tr number outgoing =>
      ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ','] ++ transitionChars tr ++ [','] ++
        natChars number.val ++ [','] ++
        (if outgoing then ['o', 'u', 't'] else ['i', 'n']) ++ [']', ']']

def guidePortChars (p : Parity) (s : State) : GuidePort → List Char
  | .entrance => ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
      nameChars s ++ [']']
  | .edge i => ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ','] ++ parityChars p ++ [','] ++
      nameChars s ++ [','] ++ natChars i.val ++ [']']
  | .fork => ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '['] ++ parityChars p ++ [','] ++
      nameChars s ++ [']']

def resetKeyChars : ResetKey → List Char
  | .continueKey => ['c', 'o', 'n', 't', 'i', 'n', 'u', 'e']
  | .terminalKey => ['t', 'e', 'r', 'm', 'i', 'n', 'a', 'l']
  | .dormant s => ['d', 'o', 'r', 'm', 'a', 'n', 't', '-'] ++ nameChars s

/-- The source spelling of a typed label, as a character list. -/
def labelChars : Label → List Char
  | .north port => northPortChars port
  | .guide p s port => guidePortChars p s port
  | .resetStart p key =>
      ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
        resetKeyChars key ++ [']']

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Passes.Fan.StoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- The direction receiving each source store-start port. -/
def receiveDir : StoreEdge → Direction 3
  | .saSa2 => xp | .saSb | .sbSc => zm

/-- The source move selected by a receiving store-start port. -/
def receiver (p : Parity) (s : State) (b : Bool) : StoreEdge →
    Position 3 × PhysicalTile 3 Label
  | .saSa2 => (pos (-1) (sourceStartY b) 0,startSecondTile p s b)
  | .saSb => (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b)
  | .sbSc => (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b)

/-- Tiles beyond the store-start prefix have no store-start edge label. -/
def NoStart (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (tr : Transition) (k : StoreEdge),
    t e ≠ some (.north (.store tr k))

end Tile.Construction.Passes.Fan.StoreStart



end

-- source: Tile.Construction.Passes.Fan.ReturnInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Original source direction for an internal return edge. -/
def out (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) : Direction 3 :=
  toward (returnPoint p (output s b).1 i) (successor p (output s b).1 i)

/-- Actual shifted return occurrence, with all native face patches retained. -/
def move (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) : PhysicalMove 3 Label :=
  let a := returnPoint p (output s b).1 i
  (northShift (sourceStoreY (output s b).1) (pos a.1 a.2.1 a.2.2),changedReturnTile p s b i)

/-- The input side is changed only at the excursion landing. -/
def back (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) : Direction 3 :=
  if i.val = 0 then zm else toward (returnPoint p w i) (predecessor p w i)

end Tile.Construction.Passes.Fan.ReturnInternal



end

-- source: Tile.Construction.Passes.Fan.StoreBridgeReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreBridgeReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

/-- Absence of the incoming first-store-bridge label. -/
def NoBridgeZero (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (tr : Transition), t e ≠ some (.north (.bridge tr 0 false))

/-- The four source run lengths all leave a previous run row at the bridge cut. -/
theorem count_two (b w : Bool) : 2 ≤ northRunCount b w := by
  cases b <;> cases w <;> decide

/-- The last actual north-run row, immediately before the bridge. -/
def lastIndex (s : State) (b : Bool) : Fin (northRunCount b (output s b).1) :=
  ⟨northRunCount b (output s b).1 - 1,by have h := count_two b (output s b).1; omega⟩

end Tile.Construction.Passes.Fan.StoreBridgeReceivers



end

-- source: Tile.Construction.Passes.Fan.ExcursionExit
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

def NoExit (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) , t e ≠
      some (.excursion q st bit .exit)

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Every native return path contains its source entry vertex. -/
theorem return_length_pos (p : Parity) (w : Bool) : 0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

def firstReturnIndex (p : Parity) (s : State) (b : Bool) :
    Fin (returnPoints p (output s b).1).length := ⟨0,return_length_pos p _⟩

open Tile.ATAM

open Tile.Construction.Passes.Fan.ExcursionReceivers

/-- The final excursion step hands off to the patched return entry; earlier
steps continue to the next private excursion index. -/
def nextTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) : PhysicalTile 3 Label :=
  if h : i.val + 1 < (excursionPoints (output s b)).length then
    excursionTile p s b ⟨i.val + 1,h⟩
  else changedReturnTile p s b (firstReturnIndex p s b)

end Tile.Construction.Passes.Fan.ExcursionExit



end

-- source: Tile.Construction.Passes.Fan.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralExcursion

def rawStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let ys := sourceStartY b
  let y := sourceStoreY w
  let x := storeX p
  [pos 0 ys 0] ++
    (if p then [pos (-1) ys 0] else []) ++
    [pos x ys 1, pos x ys 2] ++
    (List.finRange (northRunCount b w)).map (fun i =>
      pos x (ys + 1 + (i.val : Int)) 2) ++
    (if p then
      [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1,
        pos 2 y 1, pos 2 y 0]
    else
      [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0])

def nativeStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStorePositions p b w).flatMap fun q =>
    if q = pos (storeX p) y 2 then
      [pos (storeX p) y 2, northShift y q]
    else [northShift y q]

def returnPathPositions (p : Parity) (w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown p w i then
      [translated, pos (if p then 5 else 3) y 3]
    else [translated]

def nativeReturnPositions (p : Parity) (w : Bool) : List (Position 3) :=
  returnPathPositions p w ++
    (if p then [pos 7 1 0]
    else [pos 5 1 0, pos 6 1 0, pos 7 1 0])

def excursionPositions (w : Output) : List (Position 3) :=
  (List.finRange (excursionPoints w).length).map fun i =>
    let q := excursionPoint w i
    pos q.1 q.2.1 q.2.2

def readerPositions (b : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
    List Tile.Construction.Passes.Fan.StructuralReader.Role).map (readerPos b)

def guidePositions : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    pos q.1 q.2.1 q.2.2

def stationPositions (p : Parity) (b : Bool) (w : Output) : List (Position 3) :=
  readerPositions b ++ nativeStorePositions p b w.1 ++
    excursionPositions w ++ nativeReturnPositions p w.1 ++ guidePositions ++ [pos 31 1 0]

end Tile.Construction.Passes.Fan.Positions



end

-- source: Tile.Construction.Passes.Fan.TerminalTailReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

/-- Number of edges after the third terminal row. -/
def count (p : Parity) : Nat := if p then 3 else 2

/-- Remaining raw terminal input port. -/
def port (p : Parity) (s : State) (b : Bool) (k : Nat) : NorthPort :=
  if p then .oddRepair (transition p s b) (k + 2) else .evenDrop (transition p s b)
                                                          ⟨k % 2, Nat.mod_lt _ (by decide)⟩

/-- Odd horizontal suffix edges receive west; all final drops receive above. -/
def receiveDir (p : Parity) (k : Nat) : Direction 3 :=
  if p && decide (k < 2) then xm else zp

/-- Source target of the k-th edge after the third terminal row. -/
def rawNextMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (output s b).1
  if p then
    if k = 0 then (pos 1 y 1, tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3)))
    else if k = 1 then (pos 2 y 1, tile2 xm (.north (.oddRepair tr 3)) zm
                        (.north (.oddRepair tr 4)))
    else (pos 2 y 0, tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))
  else if k = 0 then (pos 2 y 1, tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1)))
  else (pos 2 y 0, tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))

/-- The actual target, including north17 translation and the final excursion patch. -/
def nextMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  let m := rawNextMove p s b k
  (northShift (sourceStoreY (output s b).1) m.1, changedStoreTile p s b m.1 m.2)

/-- No remaining terminal input port on any face. -/
def NoTail (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (s : State) (b : Bool) (k : Nat),
    t e ≠ some (.north (port p s b k))

end Tile.Construction.Passes.Fan.TerminalTailReceivers



end

-- source: Tile.Construction.Passes.Fan.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralReader

set_option backward.isDefEq.respectTransparency false in
/-- Seven internal reader edges; the eighth tile hands off to the store. -/
inductive Edge where
  | ln0 | ln1 | bi | cp | branch | q | d
  deriving DecidableEq, Fintype

def source : Edge → Role
  | .ln0 => .lu | .ln1 => .ln | .bi => .pb | .cp => .bl
  | .branch => .en | .q => .branch | .d => .branchBack

def target : Edge → Role
  | .ln0 => .ln | .ln1 => .pb | .bi => .bl | .cp => .en
  | .branch => .branch | .q => .branchBack | .d => .branchLow

def out (b : Bool) : Edge → Direction 3
  | .ln0 | .ln1 | .cp => xp
  | .bi => zm
  | .branch | .d => if b then yp else ym
  | .q => xm

def port (p : Parity) (s : State) (b : Bool) : Edge → NorthPort
  | .ln0 => .ln p s 0 | .ln1 => .ln p s 1
  | .bi => .bi p s | .cp => .cp p s | .branch => .branch p s b
  | .q => .q p s b | .d => .d p s b

end Tile.Construction.Passes.Fan.ReaderRoute



end

-- source: Tile.Construction.Passes.Delay.StagePrefixBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

abbrev RPt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

/-- The low-x part of a serial excursion consists of its two straight
boundary edges, at y=2 and z=0 or z=1. -/
def ExcursionRegion (q : RPt) : Prop :=
  31 ≤ q.1 ∧ (q.1 ≤ 32 → q.2.1 = 2 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1)

def GoodEdge (a b : RPt) : Prop :=
  ExcursionRegion a ∧ ExcursionRegion b ∧
    ((33 ≤ a.1 ∧ 33 ≤ b.1) ∨ (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2))

def GoodPath : List RPt → Prop
  | [] => True
  | [a] => ExcursionRegion a
  | a :: b :: rest => GoodEdge a b ∧ GoodPath (b :: rest)

/-- In columns 31 and 32, serial paths stay on the y=2 launch/return
edges or on the z=5 reset tail. Interior excursion points lie farther east. -/
def BoundaryRegion (q : Position 3) : Prop :=
  31 ≤ q 0 ∧ (q 0 ≤ 32 → 2 ≤ q 1 ∧ q 1 ≤ 8 ∧ 0 ≤ q 2 ∧ q 2 ≤ 5 ∧
    (q 1 = 2 ∨ q 2 = 5))

instance (q : Position 3) : Decidable (BoundaryRegion q) :=
  inferInstanceAs (Decidable (_ ∧ (_ → _ ∧ _ ∧ _ ∧ _ ∧ (_ ∨ _))))

end Tile.Construction.Passes.Delay.StagePrefixBoundary



end

-- source: Tile.Construction.Passes.Fan.ReturnBridgeReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnBridgeReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Index of the original row just above the inserted native return bridge. -/
def crossingIndex (p : Parity) (w : Bool) : Fin (returnPoints p w).length :=
  ⟨(if p then 4 else 0) + (if w then 4 else 0) + 3,
    by cases p <;> cases w <;> decide⟩

/-- The crossing is internal to every source return polyline. -/
theorem crossing_next_lt (p : Parity) (w : Bool) :
    (crossingIndex p w).val+1 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

end Tile.Construction.Passes.Fan.ReturnBridgeReceivers



end

-- source: Tile.Construction.Passes.Fan.TerminalFirstReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalFirstReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

/-- The parity-specific first terminal output label. -/
def port (p : Parity) (s : State) (b : Bool) : NorthPort :=
  if p then .oddRepair (transition p s b) 0 else .evenJog (transition p s b) 0

/-- The receiving direction on the second terminal row. -/
def receiveDir (p : Parity) : Direction 3 := if p then zp else xm

/-- The raw second terminal move retains the source next-edge label. -/
def rawNextMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  if p then (pos (-1) (sourceStoreY (output s b).1) 1,
    tile2 zp (.north (.oddRepair (transition p s b) 0)) xp
        (.north (.oddRepair (transition p s b) 1)))
  else (pos 1 (sourceStoreY (output s b).1) 2,
    tile2 xm (.north (.evenJog (transition p s b) 0)) xp (.north (.evenJog (transition p s b) 1)))

/-- The second terminal row after the north17 translation. Its tile is unpatched. -/
def nextMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (pos (if p then -1 else 1) (sourceStoreY (output s b).1 + 1) (if p then 1 else 2),
    (rawNextMove p s b).2)

/-- Absence of both parity-specific first terminal ports. -/
def NoFirst (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (s : State) (b : Bool), t e ≠ some (.north (port p s b))

end Tile.Construction.Passes.Fan.TerminalFirstReceivers



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

/-- Two source points differ by exactly one unit on exactly one axis. -/
def Adjacent (a b : Pt) : Prop :=
  (a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1)) ∨
  (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1+1 = b.2.1 ∨ b.2.1+1 = a.2.1)) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2+1 = b.2.2 ∨ b.2.2+1 = a.2.2))

/-- Source corners are aligned when at least two coordinates agree. -/
def Aligned (a b : Pt) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1) ∨
  (a.1 = b.1 ∧ a.2.2 = b.2.2) ∨
  (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2)

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

/-- First raw terminal tile, with the source parity-selected outgoing port. -/
def rawTerminalTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  if p then tile2 ym (.north (.northPath (transition p s b) (northRunCount b (output s b).1)))
    zm (.north (.oddRepair (transition p s b) 0))
  else tile2 ym (.north (.northPath (transition p s b) (northRunCount b (output s b).1)))
    xp (.north (.evenJog (transition p s b) 0))

/-- First native terminal tile: ym receives bridge 0 true, with the original
parity-selected outgoing label and direction unchanged. -/
def terminalTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  if p then tile2 ym (.north (.bridge (transition p s b) 0 true))
    zm (.north (.oddRepair (transition p s b) 0))
  else tile2 ym (.north (.bridge (transition p s b) 0 true))
    xp (.north (.evenJog (transition p s b) 0))

/-- North17 translates the first terminal row from Y to Y+1. -/
def terminalMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (pos (storeX p) (sourceStoreY (output s b).1 + 1) 2,terminalTile p s b)

/-- Absence of the incoming outgoing first-store-bridge label. -/
def NoBridgeTrue (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (tr : Transition), t e ≠ some (.north (.bridge tr 0 true))

end Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers



end

-- source: Tile.Construction.Passes.Fan.TerminalSecondReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalSecondReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

/-- The parity-specific second terminal output label. -/
def port (p : Parity) (s : State) (b : Bool) : NorthPort :=
  if p then .oddRepair (transition p s b) 1 else .evenJog (transition p s b) 1

/-- Both third terminal tiles receive from the west. -/
def receiveDir (_p : Parity) : Direction 3 := xm

/-- The raw third terminal move retains the next source output port. -/
def rawNextMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  if p then (pos 0 (sourceStoreY (output s b).1) 1,
    tile2 xm (.north (.oddRepair (transition p s b) 1)) xp
        (.north (.oddRepair (transition p s b) 2)))
  else (pos 2 (sourceStoreY (output s b).1) 2,
    tile2 xm (.north (.evenJog (transition p s b) 1)) zm (.north (.evenDrop (transition p s b) 0)))

/-- The third terminal row after north17 translation, without a tile patch. -/
def nextMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (pos (if p then 0 else 2) (sourceStoreY (output s b).1 + 1) (if p then 1 else 2),
    (rawNextMove p s b).2)

/-- Absence of both parity-specific second terminal ports. -/
def NoSecond (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (s : State) (b : Bool), t e ≠ some (.north (port p s b))

end Tile.Construction.Passes.Fan.TerminalSecondReceivers



end

-- source: Tile.Construction.Passes.Fan.SpellWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellWord

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

/-- A word piece: the `FAN` token, the `BF` token, or a literal. -/
inductive Piece where
  | fan
  | bf
  | lit (s : String)

/-- The string of a piece, for token spellings `F`, `B`. -/
def pieceStr (F B : String) : Piece → String
  | .fan => F
  | .bf => B
  | .lit s => s

/-- The rendering of a word. -/
def renderW (F B : String) (w : List Piece) : String := concat (w.map (pieceStr F B))

/-- A literal piece is nonempty and has no `F` (70) and no `B` (66) byte. -/
def GoodP : Piece → Prop
  | .lit s => 0 < s.utf8ByteSize ∧ NoByte 70 s ∧ NoByte 66 s
  | _ => True

def GoodW (w : List Piece) : Prop := ∀ x ∈ w, GoodP x

/-- The side token names. -/
def fanTok (side : Fin 4) : String := "FAN" ++ toString side.val

def bfTok (side : Fin 4) : String := "BF" ++ toString side.val

/-- The reverse side replacement. -/
def unSide (side : Fin 4) (s : String) : String :=
  (s.replace (fanTok side) "FAN0").replace (bfTok side) "BF0"

/-- The decimal rank of a control state. -/
def SR (s : State) : String := toString (stateRank s).val

/-- `c43-r1-FAN0:` + `pre`, then `FAN0` + `post`. -/
def oneW (pre post : String) : List Piece :=
  [.lit "c43-r1-", .fan, .lit pre, .fan, .lit post]

/-- A north-base reader label. -/
def baseW (head : String) (p : Parity) (s : State) (tail : String) : List Piece :=
  oneW (":north[north17[base," ++ head ++ paritySpell p ++ "," ++ paritySpell p ++ ":k")
    ("." ++ SR s ++ tail)

/-- A label carrying a whole transition tuple. -/
def tupW (pre : String) (tr : Transition) (tail : String) : List Piece :=
  [.lit "c43-r1-", .fan, .lit (pre ++ paritySpell tr.parity ++ "," ++ paritySpell tr.parity ++
      ":k"),
   .fan, .lit ("." ++ SR tr.current ++ "," ++ bitSpell tr.readBit ++ "," ++
      bitSpell tr.writtenBit ++ "," ++ paritySpell tr.parity ++ ":k"),
   .fan, .lit ("." ++ SR tr.next ++ tail)]

def northWord : NorthPort → List Piece
  | .lo p s n => baseW "lo[" p s ("," ++ toString n ++ "]]]")
  | .ln p s n => baseW "ln[" p s ("," ++ toString n.val ++ "]]]")
  | .bi p s => baseW "bi[" p s "]]]"
  | .cp p s => baseW "cp[" p s "]]]"
  | .branch p s b => baseW "branch[" p s ("," ++ bitSpell b ++ "]]]")
  | .q p s b => baseW "q[" p s ("," ++ bitSpell b ++ "]]]")
  | .d p s b => baseW "d[" p s ("," ++ bitSpell b ++ "]]]")
  | .sa p s b => baseW "sa[" p s ("," ++ bitSpell b ++ "]]]")
  | .store tr e => tupW ":north[north17[base,store[" tr ("," ++ storeEdgeSpell e ++ "]]]")
  | .northPath tr n => tupW ":north[north17[base,np[" tr ("," ++ toString n ++ "]]]")
  | .evenJog tr e => tupW ":north[north17[base,even-jog[" tr ("," ++ toString e.val ++ "]]]")
  | .evenDrop tr e => tupW ":north[north17[base,even-drop[" tr ("," ++ toString e.val ++ "]]]")
  | .oddRepair tr n => tupW ":north[north17[base,odd-repair[" tr ("," ++ toString n ++ "]]]")
  | .returnPath tr n => tupW ":north[north17[base,return[" tr ("," ++ toString n ++ "]]]")
  | .bridge tr n out => tupW ":north[north17[bridge," tr
      ("," ++ toString n.val ++ "," ++ (if out then "out" else "in") ++ "]]")

/-- A release-route label: `pre`, then `FAN0.OUT`. -/
def routeW (pre : String) : List Piece := oneW pre ".OUT"

def word : Label → List Piece
  | .north g => northWord g
  | .guide p s .entrance => oneW (":guide-in[" ++ paritySpell p ++ ",") ("." ++ SR s ++ "]")
  | .guide p s (.edge i) => oneW (":edge[guide," ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ toString i.val ++ "]")
  | .guide p s .fork => oneW (":guide-fork[" ++ paritySpell p ++ ",") ("." ++ SR s ++ "]")
  | .excursion p s b .entrance => oneW (":fanx-in[" ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ bitSpell b ++ "]")
  | .excursion p s b (.edge i) => oneW (":edge[fanx," ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ bitSpell b ++ "," ++ toString i ++ "]")
  | .excursion p s b .exit => oneW (":fanx-out[" ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ bitSpell b ++ "]")
  | .resetStart p .live => oneW (":reset-start[" ++ paritySpell p ++ ",") ".OUT]"
  | .resetStart p (.dormant s) => oneW (":reset-start[" ++ paritySpell p ++ ",dormant-")
      ("." ++ SR s ++ "]")
  | .west p .entrance => routeW (":reset-west-in[" ++ paritySpell p ++ "]#")
  | .west p (.edge i) => routeW (":edge[west," ++ paritySpell p ++ "," ++ toString i.val ++ "]#")
  | .west p .arrive => routeW (":reset-arrive[" ++ paritySpell p ++ "]#")
  | .route p (.tailEdge i) => routeW (":edge[tail," ++ paritySpell p ++ "," ++ toString i ++ "]#")
  | .route p .tailFork => routeW (":reset-tail-fork[" ++ paritySpell p ++ "]#")
  | .route p (.lowerStart first) => routeW (":reset-lower[" ++ paritySpell p ++ "," ++
      (if first then "first" else "middle") ++ "]#")
  | .route p .upperStart => routeW (":reset-upper[" ++ paritySpell p ++ "]#")
  | .route p (.lowerEdge first i) => routeW (":edge[fanlower," ++ paritySpell p ++ "," ++
      (if first then "first" else "middle") ++ "," ++ toString i ++ "]#")
  | .route p (.headEdge i) => routeW (":edge[fanhead," ++ paritySpell p ++ "," ++
      toString i ++ "]#")
  | .gateWire p k => routeW (":fan-gate[" ++ paritySpell p ++ "," ++ toString (bayName k) ++ "]#")
  | .bfLaunch p => [.lit "c43-r1-", .bf,
      .lit (":north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,3]]]")]
  | .bfReaderStart p => [.lit "c43-r1-", .bf,
      .lit (":north[north17[base,ln[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,0]]]")]

/-- No `F` and no `B` byte. -/
def NB (s : String) : Prop := NoByte 70 s ∧ NoByte 66 s

instance (s : String) : Decidable (NB s) := inferInstanceAs (Decidable (_ ∧ _))

end Tile.Construction.Passes.Fan.SpellWord



end

-- source: Tile.Construction.Passes.Delay.StoreNorth
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreNorth

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

theorem northRunCount_pos (b w : Bool) : 0 < northRunCount b w := by
  cases b <;> cases w <;> decide

def firstNorthRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Label :=
  northRunTile μ p s b ⟨0, northRunCount_pos b (delta s b).1⟩

end Tile.Construction.Passes.Delay.StoreNorth



end

-- source: Tile.Construction.Passes.Delay.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.ReaderReceivers

open Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Construction.Passes.Delay.Store

/-- The actual reader sequence through the first native store tile. -/
def readerStoreRoute (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  [(readerPos b .lu, readerTile μ p s b .lu),
   (readerPos b .ln, readerTile μ p s b .ln),
   (readerPos b .pb, readerTile μ p s b .pb),
   (readerPos b .bl, readerTile μ p s b .bl),
   (readerPos b .en, readerTile μ p s b .en),
   (readerPos b .branch, readerTile μ p s b .branch),
   (readerPos b .branchBack, readerTile μ p s b .branchBack),
   (readerPos b .branchLow, readerTile μ p s b .branchLow),
   (pos 0 (sourceStartY b) 0, startTile μ p s b)]

end Tile.Construction.Passes.Delay.ReaderRoute



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- The original namespace predicate, copied without strengthening or loss. -/
def Pre (pfx label : String) : Prop := ∃ rest, label = pfx ++ rest

def cbpLft (odd : Bool) : String :=
  if odd then "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]"
  else "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]"

def CBPNative (x : String) : Prop :=
  Pre "c43-r1-BF0:" x ∨ Pre "c43-r1-FUP0:" x ∨ x = cbpLft false ∨ x = cbpLft true

def CBPCodebookNamespaced : Prop :=
  (∀ (odd : Bool) (i : Nat) (t : Nat × Bool × String),
      (if odd then oddTemplates else evenTemplates)[i]? = some t →
        Pre "c43-r1-BF0:" t.2.2) ∧
  (∀ (odd : Bool) (i : Nat) (x : String),
      (if odd then oddPrivate else evenPrivate)[i]? = some x → CBPNative x)

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

abbrev Name := Tile.Construction.Native.CommonSelectSourceDecoder.StateName

/-- The four entries preceding q0 in the common source-name array. -/
inductive Header where
  | align | out | pace | select

def Header.index : Header → Nat
  | .align => 0
  | .out => 1
  | .pace => 2
  | .select => 3

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

/-- The four semantic pairs are compared by constructor and Nat fields.
No equality instance or replacement table of source names is introduced. -/
def semTakeB : Tile.Construction.Native.CommonSelectSourceDecoder.StateName →
    Tile.Construction.Native.CommonSelectSourceDecoder.StateName → Bool
  | .q s, .q t => decide ((s = 0 ∧ t = 2282) ∨ (s = 1 ∧ t = 1046) ∨
      (s = 1666 ∧ t = 2282) ∨ (s = 2357 ∧ t = 1046))
  | _, _ => false

/-- Annotate the installed numeric edge through the existing semantic array.
Read and written bits remain part of the edge; no output-only test is used. -/
def namedTakeB (s : Nat) (b bp : Bool) (t : Nat) : Bool :=
  !b && bp && match Tile.Construction.Family.SelectSpelling.stationStateNames[s]?,
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | some a, some z => semTakeB a z
    | _, _ => false

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Passes.Fan.ReturnRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

/-- Source coordinate after north17 translation. -/
def atPos (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) : Position 3 :=
  let a := returnPoint p w i
  northShift (sourceStoreY w) (pos a.1 a.2.1 a.2.2)

/-- The optional inserted return-bridge coordinate. -/
def bridgePos (p : Parity) (w : Bool) : Position 3 :=
  pos (if p then 5 else 3) (sourceStoreY w) 3

/-- Actual excursion endpoint immediately below the first native return tile. -/
def parent (w : Bool) : Position 3 := pos 3 (storedY w) (-1)

/-- Coordinates placed by one original source row and its optional insertion. -/
def footprint (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) : Finset (Position 3) :=
  if crossesDown p w i then {atPos p w i,bridgePos p w} else {atPos p w i}

/-- Occupancy before source row k, with every earlier native insertion included. -/
def occupied (p : Parity) (w : Bool) (k : Nat) : Finset (Position 3) :=
  insert (parent w) ((Finset.univ.filter fun i : Fin (returnPoints p w).length => i.val < k).biUnion
    (footprint p w))

/-- Native source expansion retains the translated row before its optional bridge. -/
def expanded (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) : List (PhysicalMove 3 Label) :=
  if crossesDown p (output s b).1 i then
    [Tile.Construction.Passes.Fan.ReturnInternal.move p s b i,returnBridge p s b]
  else [Tile.Construction.Passes.Fan.ReturnInternal.move p s b i]

end Tile.Construction.Passes.Fan.ReturnRoute



end

-- source: Tile.Construction.Passes.Fan.ReturnLoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnLoEntry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Final original return index before the native Lo suffix. -/
def lastIndex (p : Parity) (w : Bool) : Fin (returnPoints p w).length :=
  ⟨(returnPoints p w).length-1,by
    have h := Tile.Construction.Passes.Fan.ExcursionExit.return_length_pos p w
    omega⟩

/-- Last source row, including every native return patch. -/
def lastMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.ReturnInternal.move p s b (lastIndex p (output s b).1)

end Tile.Construction.Passes.Fan.ReturnLoEntry



end

-- source: Tile.Construction.Passes.Fan.ExcursionRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ExcursionExit

/-- Source excursion positions followed by the return-entry sentinel. -/
def atPos (w : Output) (n : Nat) : Position 3 :=
  if h : n < (excursionPoints w).length then
    let a := excursionPoint w ⟨n,h⟩
    pos a.1 a.2.1 a.2.2
  else pos 3 (storedY w.1) 0

def move (p : Parity) (s : State) (b : Bool) (n : Nat) : PhysicalMove 3 Label :=
  (atPos (output s b) n,
    if h : n < (excursionPoints (output s b)).length then
      excursionTile p s b ⟨n,h⟩
    else changedReturnTile p s b (firstReturnIndex p s b))

/-- Only the native store endpoint and prior excursion vertices are occupied. -/
def occupied (w : Output) (n : Nat) : Finset (Position 3) :=
  insert (pos 2 (storedY w.1) 0) ((Finset.range n).image (atPos w))

end Tile.Construction.Passes.Fan.ExcursionRoute



end

-- source: Tile.Construction.Passes.Fan.ExcursionEntrance
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Construction.Passes.Fan.ExcursionEntranceExclusion

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Every source output has an excursion first vertex. -/
theorem length_pos (w : Output) : 0 < (excursionPoints w).length := by decide +revert

def firstIndex (w : Output) : Fin (excursionPoints w).length := ⟨0,length_pos w⟩

/-- First excursion move at the source entrance coordinate. -/
def entryMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 2 (storedY (output s b).1) (-1),excursionTile p s b (firstIndex (output s b)))

/-- The patched final DST is the terminal suffix's last target. -/
def storeLast (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove p s b
      (Tile.Construction.Passes.Fan.TerminalTailReceivers.count p - 1)

end Tile.Construction.Passes.Fan.ExcursionEntrance



end

-- source: Tile.Construction.Passes.Fan.ReaderExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.ReaderRoute

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

/-- No face carries a selected internal reader port, at any control. -/
def NoReader (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) (k : Edge),
    t e ≠ some (.north (port q st bit k))

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

end Tile.Construction.Passes.Fan.ReaderExclusion



end

-- source: Tile.Construction.Passes.Fan.ReaderJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ReaderRoute Tile.Construction.Passes.Fan.ReaderExclusion

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Incoming direction at the source role; this face meets placed material. -/
def back (b : Bool) : Edge → Direction 3
  | .ln0 => zm | .ln1 | .bi | .branch => xm | .cp => zp
  | .q => if b then ym else yp | .d => xp

/-- Initial local blockers for the reader: LU predecessor and the
unselected read guard. -/
def readerInitial (b : Bool) : Finset (Position 3) :=
  {pos (-1) 1 0, if b then pos 2 0 0 else pos 2 2 0}

end Tile.Construction.Passes.Fan.ReaderJoint



end

-- source: Tile.Construction.Passes.Fan.ReturnBridge
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnBridge

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.ReturnBridgeReceivers

open Tile.Construction.Passes.Fan.ReturnBridgeExclusion

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- The producer-side receiver is the inserted bridge; its output-side receiver
is the original successor with its incoming face patched. -/
def receiver (p : Parity) (s : State) (b v : Bool) : PhysicalTile 3 Label :=
  if v then changedReturnTile p s b
    ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩
  else (returnBridge p s b).2

/-- Actual source occurrence immediately above the inserted bridge. -/
def currentMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.ReturnInternal.move p s b (crossingIndex p (output s b).1)

/-- Actual patched source successor immediately below the inserted bridge. -/
def nextMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.ReturnInternal.move p s b
    ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩

/-- Even/write-false reaches the crossing by its final z lift; the other
source paths reach it from the preceding downward row. -/
def crossingBack (p : Parity) (w : Bool) : Direction 3 :=
  if !p && !w then zm else yp

end Tile.Construction.Passes.Fan.ReturnBridge



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

instance : DecidableRel Aligned := fun a b => by
  unfold Aligned
  infer_instance

/-- Consecutive corners aligned, as a test on the corners. -/
def alignedB : List Pt → Bool
  | a :: b :: rest => decide (Aligned a b) && alignedB (b :: rest)
  | _ => true

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Passes.Delay.StorePrefix
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StorePrefix

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Inventory

def oddReaderStorePrefix (μ : Mode) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerStoreRoute μ .odd s b ++
    [(pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b)]

/-- The last source store start: even uses SA, odd its extra SA2 cell. -/
def riseMove (μ : Mode) (p : Parity) (s : DState) (b : Bool) : PhysicalMove 3 Label :=
  (pos (storeX p) (sourceStartY b) 0,
    if p == .odd then startSecondTile μ p s b else startTile μ p s b)

/-- Common reader prefix up to the source cell that rises into the store. -/
def readerRisePrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  match p with
  | .even => readerStoreRoute μ p s b
  | .odd => oddReaderStorePrefix μ s b

end Tile.Construction.Passes.Delay.StorePrefix



end

-- source: Tile.Construction.Passes.Fan.ExcursionCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.Construction.Passes.Fan.RouteComposition

def prefixOccupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  occupiedAfter (readerInitial b) (readerPiece p s b ++ nativeStorePiece p s b)

end Tile.Construction.Passes.Fan.ExcursionCompose



end

-- source: Tile.Construction.Passes.Fan.ReturnCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.Construction.Passes.Fan.ReturnRoute

open Tile.Construction.Passes.Fan.RouteComposition

def prefixOccupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  occupiedAfter (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b)

end Tile.Construction.Passes.Fan.ReturnCompose



end

-- source: Tile.Construction.Passes.Fan.StationCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.Positions

def readerOccupied (b : Bool) : Finset (Position 3) :=
  (readerPositions b).foldl (fun acc q => insert q acc) (readerInitial b)

def storeTail (p : Parity) (s : State) (b : Bool) :
    List (PhysicalMove 3 Label) := (nativeStorePiece p s b).drop 1

end Tile.Construction.Passes.Fan.StationCompose



end

-- source: Tile.Construction.Passes.Fan.GuideCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.GuideCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StationRoute

open Tile.Construction.Passes.Fan.RouteComposition

def prefixOccupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  occupiedAfter (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      (nativeReturnPiece p s b).dropLast)

def fullOccupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  occupiedAfter (readerInitial b) (nativeStationPiece p s b)

end Tile.Construction.Passes.Fan.GuideCompose



end

-- source: Tile.Construction.Passes.Delay.TrvRouteExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvRouteExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.FrameExclusion

open Tile.Construction.Travel.TrvRoute

def ClassifiedTile (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (t : PhysicalTile 3 String) : Prop :=
  ∀ e g, InternalReceiverQuery e g → t e = some (spell g) →
    e = zp ∧ spell g = nextLaunch p k

def ClassifiedPiece (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ m ∈ xs, ClassifiedTile p k m.2

end Tile.Construction.Passes.Delay.TrvRouteExclusion



end


