-- Prove2me | Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
-- name    : Tile_Construction_Passes_Lift_PaintLiftGeom_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:25:47.433032+00:00
-- url     : https://prove2.me/theorems/9afd9e5a-9055-4e57-a16f-49f904eb7a54
-- title:
--   Passes.Lift.PaintLiftGeom and 25 more modules
-- statement:
--   Definition layer of 26 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Tdm.StationRef`, `Tile.Construction.Passes.Lift.Lft1StationOrient`, `Tile.Construction.Passes.Delay.TurnConsistent`, `Tile.Construction.Passes.Tdm.SpellInj`, `Tile.Construction.Passes.Lift.PaintLiftStock`, `Tile.Construction.Passes.Delay.FieldSeparation`, `Tile.Construction.Passes.Cbp.RawOffered`, `Tile.Construction.Passes.Fup.G4CensusRoute`, `Tile.Construction.Passes.Delay.SpellFaithful2`, `Tile.Construction.Passes.Lift.Lft1RouteOrient`, `Tile.Construction.Passes.Lift.PaintLiftRoute`, `Tile.Construction.Passes.Lift.Lift1JBase`, `Tile.Construction.Passes.Lift.PaintLiftCopy`, `Tile.Construction.Passes.Lift.PaintLiftStation`, `Tile.Construction.Passes.Lift.PaintLiftPass`, `Tile.Construction.Passes.Delay.DepositLiftBoundary`, `Tile.Construction.Passes.Delay.DepositTdmBoundary`, `Tile.Construction.Passes.Delay.DepositTravelBoundary`, `Tile.Construction.Passes.Delay.ReturnReceivers`, `Tile.Construction.Passes.Fup.G4CensusShear`, `Tile.Construction.Passes.Lift.Lft1LabelDir`, `Tile.Construction.Passes.Lift.LftCopyGrammar`, `Tile.Construction.Passes.Delay.DepositTdnBoundary`, `Tile.Construction.Passes.Fup.G4LabCensus`, `Tile.Construction.Passes.Lift.PaintLiftRaw`, `Tile.Construction.Passes.Lift.PaintLiftGeom`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Passes_Lift_Lift1J_mem_stockG_t0`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/StationRef.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1StationOrient.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TurnConsistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/SpellInj.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/PaintLiftStock.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/FieldSeparation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/RawOffered.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4CensusRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/SpellFaithful2.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1RouteOrient.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/PaintLiftRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lift1JBase.lean and 14 more modules

import Definitions.hex_55.hex_b0.Def_Tile_Construction_Passes_Lift_PaintChain
import Definitions.hex_31.hex_2f.Def_Tile_Construction_Travel_J
import Definitions.hex_a7.hex_76.Def_Tile_Construction_Passes_Fup_G4CensusStation
import Definitions.hex_bb.hex_09.Def_Tile_Construction_Passes_Lift_Lift1RouteJ
import Definitions.hex_89.hex_12.Def_Tile_Construction_Passes_Delay_TerminalIndexed
import Theorems.hex_77.hex_58.Thm_Tile_Construction_Passes_Lift_Lift1J_mem_stockG_t0
import Definitions.hex_39.hex_67.Def_Tile_Construction_Passes_Lift_SpellFaithful
import Definitions.hex_7c.hex_14.Def_Tile_Construction_Passes_Fup_TypedFamily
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto

-- source: Tile.Construction.Passes.Tdm.StationRef
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode modeSpell guidePortSpell)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL Ent guidePieceL guideTileL forkTileL)

/-- The TDM source spelling of the non-shear local labels of pass `j`, mode `μ`, parity `p`,
bit `b`. -/
def spellBaseM (j : Pass) (μ : Mode) (p b : Bool) : LL → String
  | .lo _ n => Tile.Construction.Passes.Tdm.North.lo j μ p n
  | .ln e => Tile.Construction.Passes.Tdm.North.localLab j μ p "ln" [toString e.val]
  | .bi => Tile.Construction.Passes.Tdm.North.localLab j μ p "bi" []
  | .cp => Tile.Construction.Passes.Tdm.North.localLab j μ p "cp" []
  | .branch v => Tile.Construction.Passes.Tdm.North.localLab j μ p "branch"
                  [Tile.Construction.Passes.Tdm.North.bitName v]
  | .q v => Tile.Construction.Passes.Tdm.North.localLab j μ p "q"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .d v => Tile.Construction.Passes.Tdm.North.localLab j μ p "d"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .sa v => Tile.Construction.Passes.Tdm.North.sa j μ p v
  | .store e => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "store"
      [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e]
  | .northPath k => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "np" [toString k]
  | .evenJog e => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "even-jog"
                      [toString e.val]
  | .evenDrop e => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "even-drop"
                      [toString e.val]
  | .oddRepair k => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "odd-repair"
                      [toString k]
  | .returnPath k => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "return" [toString k]
  | .bridge k o => Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b k o
  | .guide .entrance => modeSpell μ (guidePortSpell j p .entrance)
  | .guide (.edge i) => modeSpell μ (guidePortSpell j p (.edge i))
  | .guide .fork => modeSpell μ (guidePortSpell j p .fork)
  | .reset => Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p
  | .shear _ _ => ""
  | .missing => ""

/-- **The TDM source spelling of a local label**, with the TDM shear labels. -/
def spellM (j : Pass) (μ : Mode) (p b : Bool) : LL → String
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (spellM j μ p b l) k
  | .missing => "<missing-crossing>"
  | l => spellBaseM j μ p b l

/-- The String tile of a TDM station entry. -/
def strTileM (j : Pass) (μ : Mode) (p b : Bool) (en : Ent) : PhysicalTile 3 String :=
  relabel (spellM j μ p b) en.t

end Tile.Construction.Passes.Tdm.StationRef



end

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG Ent LL relabel inLab isPriv dirF FaceF relabelMove)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-- The String tile of a LIFT_1 station entry. -/
def strTile (p : Parity) (s : State) (b : Bool) (en : Ent) : PhysicalTile 3 String :=
  relabel (spellC p s b) en.t

end Tile.Construction.Passes.Lift.Lft1StationOrient



end

-- source: Tile.Construction.Passes.Delay.TurnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TurnConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

/-- Position transform after cancelling the actual common entry frame.
This changes coordinates only, never the emitted move's full tile. -/
def turnedTravelPoint (L j : Nat) (q : Position 3) : Position 3 :=
  pos (32*(L:Int)+12+17*(j:Int)+q 1) (32*(L:Int)-12-q 0) (q 2)

def StationTurnSlices (read : Bool) (q : Tile.Construction.Passes.Lift.Lift1J.Pt) : Bool :=
  decide (-1 ≤ q.1 ∧ q.1 ≤ 31 ∧ -1 ≤ q.2.1 ∧ 0 ≤ q.2.2) &&
  decide (q.1=2 → q.2.1 ≤ 8 →
    (q.2.1=1 ∨ q.2.1=(if read then 2 else 0)) ∧ q.2.2=0) &&
  decide (q.1=(-1) → q.2.1 ≤ 8 → q.2.2≠3 ∧ q.2.2≠4) &&
  decide (q.1=(-1) → q.2.1 ≤ 8 →
    (q.2.1=2 ∨ q.2.1=7 ∨ q.2.1=8) → q.2.2=2) &&
  decide (q.1=(-1) → q.2.1 ≤ 8 → ¬(q.2.1=1 ∧ q.2.2=0)) &&
  decide (-1 ≤ q.1 → q.1 ≤ 2 → 0 ≤ q.2.1 → q.2.1 ≤ 2 → q.2.2≠3) &&
  decide (30 ≤ q.1 → q.2.1 ≤ 2 → q.2.1=1 ∧ q.2.2=0) &&
  decide (q.1=31 → q.2.1 ≤ 3 → q.2.1=1 ∧ q.2.2=0)

def depositInStation (v d : Int) (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt) :
    Tile.Construction.Passes.Lift.Lift1J.Pt :=
  (v+3-q.2.1+32*d,q.1-44,q.2.2)

def RepairTurnBounds (v : Int) (final : Bool)
    (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt) : Prop :=
  q.1 ≤ (if final then 52 else 46) ∧
  (q.2.1 < 0 → q.1 ≤ 45) ∧
  (q.1=52 → final=true ∧ v+4 ≤ q.2.1 ∧ q.2.1 ≤ v+7 ∧ 3 ≤ q.2.2 ∧ q.2.2 ≤ 4)

def TurnRouteGeometry (L : Nat) (r : Tile.Construction.Passes.Lift.Lift1J.Pt) : Prop :=
  ((r.1=32*(L:Int)-1 ∨ r.1=32*(L:Int)) ∧ 2 ≤ r.2.1) ∨
  (8 ≤ r.2.1 ∧ (r.2.1=8 → -4 ≤ r.1 → r.1 ≤ -1 → 5 ≤ r.2.2))

end Tile.Construction.Passes.Delay.TurnConsistent



end

-- source: Tile.Construction.Passes.Tdm.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.SpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdm.StationRef (spellM spellBaseM)

/-- The character map `M ↦ N`. -/
def phi (c : Char) : Char := if c = 'M' then 'N' else c

/-- A TDM pass read as a TDN pass. -/
def castP (jm : Pass) : Tile.Construction.Passes.Tdn.Core.Pass := ⟨jm.val, by omega⟩

/-- The mode suffix. -/
def modeStr (μ : Mode) : String := if μ then "~T" else "~D"

/-- Not a shear or missing label. -/
def NS : LL → Prop
  | .shear _ _ => False
  | .missing => False
  | _ => True

end Tile.Construction.Passes.Tdm.SpellInj



end

-- source: Tile.Construction.Passes.Lift.PaintLiftStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass shearedStationPiece shearedRoutePiece shearedStationFamily shearedRouteFamily lift1Family)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode lftFamily copyFamily sourceBits)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabelMove tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR LR)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- An index of the installed LIFT family. -/
abbrev LIdx := lftFamily.Index

/-- A generator of the LIFT family equal to the given tile. -/
def Gen (t : PhysicalTile 3 String) : Prop := ∃ idx : LIdx, lftFamily.gen idx = t

/-- The installed two-station copy pass, over the word `[true, false]`. -/
def copyRef (p : Parity) (j : Pass) (mu : Mode) : List SMove :=
  Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu
      (sourceBits ⟨1, by decide⟩ false false)

end

end Tile.Construction.Passes.Lift.PaintLiftStock



end

-- source: Tile.Construction.Passes.Delay.FieldSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FieldGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell keySpell)

open Tile.Construction.Passes.Delay.FrameExclusion

/-- A proof-side dispatcher over the three original source field types.
This is not a tile alphabet or a replacement spelling function. -/
abbrev InternalField := DState ⊕ (DKey ⊕ ResetToken)

def fieldSpell : InternalField → String
  | .inl s => stateName s
  | .inr (.inl k) => keySpell k
  | .inr (.inr token) => Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token

inductive ForeignField where
  | trvState (s : Tile.Construction.Travel.TrvControl.State)
  | lft1State (s : Tile.Construction.Passes.Lift.Lft1Control.State)
  | lftCopyState (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
  | tdmState (j : Tile.Construction.Passes.Tdm.Core.Pass)
  | tdnState (j : Tile.Construction.Passes.Tdn.Core.Pass)
  | q6State (s : Tile.Construction.Prefix.State.State)
  | probeState (s : Tile.Construction.Prefix.ProbeState.State)
  | trvKey (k : Tile.Construction.Travel.TrvKey.Key)
  | trvReset (s : Tile.Construction.Travel.TrvControl.State)
  | lft1Key (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
  | lft1Reset (s : Tile.Construction.Passes.Lift.Lft1Control.State)
  | lftCopyKey (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
  | tdmKey (j : Tile.Construction.Passes.Tdm.Core.Pass)
  | tdnKey (j : Tile.Construction.Passes.Tdn.Core.Pass)
  | q6Reset (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey)
  | probeReset (k : Tile.Construction.Prefix.ProbeReader.ResetKey)

/-- Direct dispatch to the original source functions. This does not
classify a component's launch functions as foreign state fields. -/
def foreignSpell : ForeignField → String
  | .trvState s => Tile.Construction.Travel.TrvControl.sourceStateName s
  | .lft1State s => Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s
  | .lftCopyState j => Tile.Construction.Passes.Lift.CopyFamily.passName j
  | .tdmState j => Tile.Construction.Passes.Tdm.Core.passName j
  | .tdnState j => Tile.Construction.Passes.Tdn.Core.passName j
  | .q6State s => Tile.Construction.Prefix.State.sourceName s
  | .probeState s => Tile.Construction.Prefix.ProbeState.sourceName s
  | .trvKey k => Tile.Construction.Travel.TrvKey.keyName k
  | .trvReset s => Tile.Construction.Travel.TrvSpelling.resetTokenSpell s
  | .lft1Key k => Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k
  | .lft1Reset s => Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s
  | .lftCopyKey j => Tile.Construction.Passes.Lift.CopyFamily.passKey j
  | .tdmKey j => Tile.Construction.Passes.Tdm.RouteFamily.routeKey j
  | .tdnKey j => Tile.Construction.Passes.Tdn.Core.keyName j
  | .q6Reset k => Tile.Construction.Prefix.Spelling.resetKeySpell k
  | .probeReset k => Tile.Construction.Prefix.ProbeReader.resetKeySpell k

def ForeignHead (s : String) : Prop :=
  ∃ (c : Char) (tail : String),
    'D' ≠ c ∧ 'I' ≠ c ∧ s = String.singleton c ++ tail

def loHead : String := "c43-r1-north[north17[base,lo["

def loChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[']

def LoApartC (pc : List Char) : Prop :=
  ¬ pc <+: loChars ∧ ¬ loChars <+: pc

instance (pc : List Char) : Decidable (LoApartC pc) := by
  unfold LoApartC
  infer_instance

def LoApart (s : String) : Prop :=
  ∃ pc : List Char, LoApartC pc ∧ pc <+: s.toList

end Tile.Construction.Passes.Delay.FieldGrammar

namespace Tile.Construction.Passes.Delay.FieldGrammar

end Tile.Construction.Passes.Delay.FieldGrammar



end

-- source: Tile.Construction.Passes.Cbp.RawOffered
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.RawOffered

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge Macro Side)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render pfxPass digVal outSide)

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe seedWord)

open Tile.Construction.Chain.MarkedCounter (Stage)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Chain.Word (spend zeroW length_spend)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

/-- A stage of a spent block has the length of a stage of the original block. -/
theorem spend_len {lo hi : ℕ} {ss : List Stage} {x : Stage} (hx : x ∈ spend lo hi ss) :
    ∃ y ∈ ss, x.length = y.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < ss.length := by simpa [length_spend] using hi
  refine ⟨ss[i], List.getElem_mem hi', ?_⟩
  simp only [spend, List.getElem_mapIdx]
  split <;> simp [zeroW]

theorem seedCB_width {x : List (Bool × Bool)} (hx : x ∈ seedCB n) :
    x.length = (Tile.Construction.Model.Scale.widths n).1 := by
  simp only [seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

open Tile.Construction.Select.CarriedWordSelection (codeTab codeTab_eq recTile)

open Tile.Construction.Encoding.SideEncoder (Mark Binds tileAt)

end Tile.Construction.Passes.Cbp.RawOffered



end

-- source: Tile.Construction.Passes.Fup.G4CensusRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ

/-- `l` is the label of some face of some move of `ms`. -/
def OccR (l : LR) (ms : List MoveR) : Prop := ∃ m ∈ ms, ∃ e, m.2 e = some l

/-- All labels on the faces of some moves (with repetition). -/
def labsR (ms : List MoveR) : List LR :=
  ms.flatMap fun m => [m.2 xm, m.2 xp, m.2 ym, m.2 yp, m.2 zm, m.2 zp].filterMap id

/-- The labels of `ms` are exactly the list `L`. -/
def censusCheckR (ms : List MoveR) (L : List LR) : Bool :=
  (labsR ms).all (fun x => L.contains x) && L.all (fun x => (labsR ms).contains x)

def rangeBut (n : ℕ) (holes : List ℕ) : List ℕ := (List.range n).filter fun i => !holes.contains i

def shearOf (l : LR) : List LR := (List.range 8).map fun k => LR.shear l k

def tailLabs : List LR :=
  [.resetStart, .tailFork, .lowerStart true, .upperStart] ++
      (List.range 12).map (fun i => LR.tailEdge i)

def lowerLabs (first : Bool) : List LR :=
  [.lowerStart first, .westIn] ++ (rangeBut 46 [10, 35]).map (fun i => LR.lowerEdge first i) ++
    shearOf (.lowerEdge first 10) ++ shearOf (.lowerEdge first 35)

def westLabs : List LR :=
  [.westIn, .westArrive, .lowerStart false, .upperStart] ++
      (List.range 29).map (fun i => LR.westEdge i)

def headLabs : List LR :=
  [.upperStart, .launch] ++ (rangeBut 50 [11]).map (fun i => LR.headEdge i) ++
      shearOf (.headEdge 11)

/-- **The labels of the pass-`0` route tiles.** -/
def routeLabs : List LR := tailLabs ++ lowerLabs true ++ westLabs ++ lowerLabs false ++ headLabs

/-- The route moves of `Tile.Construction.Passes.Fup.TypedFamily.routeTiles`, positions kept. -/
def routeMoves : List MoveR := TR ++ LoR true ++ WR ++ LoR false ++ HR

deriving instance Repr for LR

end Tile.Construction.Passes.Fup.G4CensusRoute



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- The literal heads of the TDN route spellings, indexed by `codeT` (the shear head
`"c43-r1-shear["` is the twelfth). -/
def tagsT : List (List Char) :=
  ["c43-r1-reset-start[".toList, "c43-r1-edge[tail,".toList, "c43-r1-reset-tail-fork[".toList,
   "c43-r1-reset-lower[".toList, "c43-r1-edge[lower,".toList, "c43-r1-reset-west-in[".toList,
   "c43-r1-edge[west,".toList, "c43-r1-reset-arrive[".toList, "c43-r1-reset-upper[".toList,
   "c43-r1-edge[head,".toList, "c43-r1-north[".toList, "c43-r1-shear[".toList]

/-- The constructor code of a route label (its index in `tagsT`). -/
def codeT : LR → ℕ
  | .resetStart => 0
  | .tailEdge _ => 1
  | .tailFork => 2
  | .lowerStart _ => 3
  | .lowerEdge _ _ => 4
  | .westIn => 5
  | .westEdge _ => 6
  | .westArrive => 7
  | .upperStart => 8
  | .headEdge _ => 9
  | .launch => 10
  | .shear _ _ => 11
  | .missing => 12

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- The literal heads of the TRAVEL keyed-return port spellings, indexed by `codeP`. -/
def tagsP : List (List Char) :=
  ["c43-r1-edge[tail,".toList, "c43-r1-reset-tail-fork[".toList, "c43-r1-reset-lower[".toList,
   "c43-r1-edge[lower,".toList, "c43-r1-reset-west-in[".toList, "c43-r1-edge[west,".toList,
   "c43-r1-reset-arrive[".toList, "c43-r1-reset-upper[".toList, "c43-r1-edge[head,".toList,
   "c43-r1-n".toList]

/-- The constructor code of a port (its index in `tagsP`). -/
def codeP : Port → ℕ
  | .tailEdge _ => 0
  | .tailFork => 1
  | .resetLower _ => 2
  | .lowerEdge _ _ => 3
  | .resetWestIn => 4
  | .westEdge _ => 5
  | .resetArrive => 6
  | .resetUpper => 7
  | .headEdge _ => 8
  | .launch => 9

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- Strip a literal prefix from a character list. -/
def cutPre : List Char → List Char → Option (List Char)
  | [], r => some r
  | c :: p, d :: r => if c = d then cutPre p r else none
  | _ :: _, [] => none

/-- First success of two partial decoders. -/
def alt {α : Type} : Option α → Option α → Option α
  | some a, _ => some a
  | none, b => b

/-- Read an `edge[...]` stem back: literal head, decimal index, closing bracket. -/
def edgeDec (pre : String) (k : Nat) (mk : Fin k → Port) (l : List Char) : Option Port :=
  match cutPre pre.toList l with
  | some r => if h : Nat.ofDigitChars 10 r.dropLast 0 < k then some (mk ⟨_, h⟩) else none
  | none => none

/-- Read a literal stem back. -/
def litDec (s : String) (a : Port) (l : List Char) : Option Port :=
  if l = s.toList then some a else none

/-- A left inverse of `stem parity` on the non-launch ports. -/
def stemDec (parity : Bool) (l : List Char) : Option Port :=
  let q := parityName parity
  alt (edgeDec ((((toString "edge[tail,") ++ (toString (q))) ++ (toString ",")) : String) 12 .tailEdge l) <|
  alt (edgeDec ((((toString "edge[lower,") ++ (toString (q))) ++ (toString ",first,")) : String) 46 (.lowerEdge .first) l) <|
  alt (edgeDec ((((toString "edge[lower,") ++ (toString (q))) ++ (toString ",middle,")) : String) 46 (.lowerEdge .middle) l) <|
  alt (edgeDec ((((toString "edge[west,") ++ (toString (q))) ++ (toString ",")) : String) 29 .westEdge l) <|
  alt (edgeDec ((((toString "edge[head,") ++ (toString (q))) ++ (toString ",")) : String) 50 .headEdge l) <|
  alt (litDec ((((toString "reset-tail-fork[") ++ (toString (q))) ++ (toString "]")) : String) .tailFork l) <|
  alt (litDec ((((toString "reset-lower[") ++ (toString (q))) ++ (toString ",first]")) : String) (.resetLower .first) l) <|
  alt (litDec ((((toString "reset-lower[") ++ (toString (q))) ++ (toString ",middle]")) : String) (.resetLower .middle) l) <|
  alt (litDec ((((toString "reset-west-in[") ++ (toString (q))) ++ (toString "]")) : String) .resetWestIn l) <|
  alt (litDec ((((toString "reset-arrive[") ++ (toString (q))) ++ (toString "]")) : String) .resetArrive l) <|
  litDec ((((toString "reset-upper[") ++ (toString (q))) ++ (toString "]")) : String) .resetUpper l

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

/-- **Carried (table `Tile.Construction.Passes.Lift.Lft1Control.rows`, column `name`)**: state names are distinct. -/
def LiftNameCodebook : Prop := Function.Injective stateName

/-- **Carried (table `Tile.Construction.Passes.Lift.Lft1Control.rows`, column `finalKey`)**: a final key is carried by
one state only. -/
def LiftFinalCodebook : Prop :=
  ∀ x x' : State, finalKey x = finalKey x' → (finalKey x).isSome → x = x'

/-- The delimiter class of the station spellings. -/
def Delim (c : Char) : Prop := c = ',' ∨ c = ']'

/-- Private base labels (one transition). -/
def privBase : LL → Bool
  | .store _ | .northPath _ | .evenJog _ | .evenDrop _ | .oddRepair _ | .returnPath _
  | .bridge _ _ => true
  | _ => false

/-- **The canonical global labels** (the image of `tag'` on the station alphabet). -/
def CanonB : GLab → Bool
  | .rdr _ _ (.lo nxt _) => !nxt
  | .rdr _ _ (.guide _) => true
  | .rdr _ _ .reset => true
  | .rdr _ _ l => isCur l
  | .prv _ _ _ (.shear l _) => privBase l
  | .prv _ _ _ l => privBase l

/-- Not a shear label. -/
def NS : GLab → Bool
  | .prv _ _ _ (.shear _ _) => false
  | _ => true

/-- The literal heads of the station spellings. -/
def stationTags : List (List Char) :=
  ["c43-r1-north[north17[base,lo[".toList, "c43-r1-north[north17[base,ln[".toList,
   "c43-r1-north[north17[base,bi[".toList, "c43-r1-north[north17[base,cp[".toList,
   "c43-r1-north[north17[base,branch[".toList, "c43-r1-north[north17[base,q[".toList,
   "c43-r1-north[north17[base,d[".toList, "c43-r1-north[north17[base,sa[".toList,
   "c43-r1-north[north17[base,store[".toList, "c43-r1-north[north17[base,np[".toList,
   "c43-r1-north[north17[base,even-jog[".toList, "c43-r1-north[north17[base,even-drop[".toList,
   "c43-r1-north[north17[base,odd-repair[".toList, "c43-r1-north[north17[base,return[".toList,
   "c43-r1-north[north17[bridge,".toList, "c43-r1-guide-in[".toList,
   "c43-r1-edge[guide,".toList, "c43-r1-guide-fork[".toList, "c43-r1-reset-start[".toList]

/-- The constructor code of a LIFT station label (its index in `stationTags`). -/
def codeG : GLab → ℕ
  | .rdr _ _ (.lo _ _) => 0
  | .rdr _ _ (.ln _) => 1
  | .rdr _ _ .bi => 2
  | .rdr _ _ .cp => 3
  | .rdr _ _ (.branch _) => 4
  | .rdr _ _ (.q _) => 5
  | .rdr _ _ (.d _) => 6
  | .rdr _ _ (.sa _) => 7
  | .prv _ _ _ (.store _) => 8
  | .prv _ _ _ (.northPath _) => 9
  | .prv _ _ _ (.evenJog _) => 10
  | .prv _ _ _ (.evenDrop _) => 11
  | .prv _ _ _ (.oddRepair _) => 12
  | .prv _ _ _ (.returnPath _) => 13
  | .prv _ _ _ (.bridge _ _) => 14
  | .rdr _ _ (.guide .entrance) => 15
  | .rdr _ _ (.guide (.edge _)) => 16
  | .rdr _ _ (.guide .fork) => 17
  | .rdr _ _ .reset => 18
  | _ => 19

/-- The fields a station label carries, uniformly (absent fields at a fixed default). -/
structure StationFields (σ : Type) where
  p : Tile.Construction.Passes.Delay.Control.Parity
  x : σ
  b : Bool
  n : ℕ
  e : Fin 2
  bit : Bool
  se : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge
  gi : Fin 62

/-- The fields of a LIFT station label. -/
def fieldsG : GLab → StationFields State
  | .rdr p x l => match l with
    | .lo nxt n => ⟨p, x, false, n, 0, nxt, .saSa2, 0⟩
    | .ln e => ⟨p, x, false, 0, e, false, .saSa2, 0⟩
    | .branch b' | .q b' | .d b' | .sa b' => ⟨p, x, false, 0, 0, b', .saSa2, 0⟩
    | .guide (.edge i) => ⟨p, x, false, 0, 0, false, .saSa2, i⟩
    | _ => ⟨p, x, false, 0, 0, false, .saSa2, 0⟩
  | .prv p s b l => match l with
    | .store e => ⟨p, s, b, 0, 0, false, e, 0⟩
    | .northPath n | .oddRepair n | .returnPath n => ⟨p, s, b, n, 0, false, .saSa2, 0⟩
    | .evenJog e | .evenDrop e => ⟨p, s, b, 0, e, false, .saSa2, 0⟩
    | .bridge k o => ⟨p, s, b, 0, k, o, .saSa2, 0⟩
    | _ => ⟨p, s, b, 0, 0, false, .saSa2, 0⟩

/-- The LIFT station label with constructor code `c` and fields `F`. -/
def buildG : ℕ → StationFields State → GLab
  | 0, F => .rdr F.p F.x (.lo F.bit F.n)
  | 1, F => .rdr F.p F.x (.ln F.e)
  | 2, F => .rdr F.p F.x .bi
  | 3, F => .rdr F.p F.x .cp
  | 4, F => .rdr F.p F.x (.branch F.bit)
  | 5, F => .rdr F.p F.x (.q F.bit)
  | 6, F => .rdr F.p F.x (.d F.bit)
  | 7, F => .rdr F.p F.x (.sa F.bit)
  | 8, F => .prv F.p F.x F.b (.store F.se)
  | 9, F => .prv F.p F.x F.b (.northPath F.n)
  | 10, F => .prv F.p F.x F.b (.evenJog F.e)
  | 11, F => .prv F.p F.x F.b (.evenDrop F.e)
  | 12, F => .prv F.p F.x F.b (.oddRepair F.n)
  | 13, F => .prv F.p F.x F.b (.returnPath F.n)
  | 14, F => .prv F.p F.x F.b (.bridge F.e F.bit)
  | 15, F => .rdr F.p F.x (.guide .entrance)
  | 16, F => .rdr F.p F.x (.guide (.edge F.gi))
  | 17, F => .rdr F.p F.x (.guide .fork)
  | 18, F => .rdr F.p F.x .reset
  | _, F => .rdr F.p F.x .missing

/-- The station alphabet: no `missing`, shears only of private labels. -/
def okL : LL → Bool
  | .missing => false
  | .shear l _ => privBase l
  | _ => true

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

/-- **Carried (table `Tile.Construction.Travel.TrvControl.rows`, column `name`)**: state names are distinct. -/
def TrvNameCodebook : Prop := Function.Injective stateName

/-- **Carried (table `Tile.Construction.Travel.TrvControl.rows`, column `finalKey`)**: a final key is carried by
one state only. -/
def TrvFinalCodebook : Prop :=
  ∀ x x' : State, finalKey x = finalKey x' → (finalKey x).isSome → x = x'

/-- **The canonical TRAVEL labels** (no shear: TRAVEL is not sheared). -/
def CanonT : GLab → Bool
  | .rdr _ _ (.lo nxt _) => !nxt
  | .rdr _ _ (.guide _) => true
  | .rdr _ _ .reset => true
  | .rdr _ _ l => isCur l
  | .prv _ _ _ l => privBase l

/-- The constructor code of a TRAVEL station label (its index in `stationTags`). -/
def codeTG : GLab → ℕ
  | .rdr _ _ (.lo _ _) => 0
  | .rdr _ _ (.ln _) => 1
  | .rdr _ _ .bi => 2
  | .rdr _ _ .cp => 3
  | .rdr _ _ (.branch _) => 4
  | .rdr _ _ (.q _) => 5
  | .rdr _ _ (.d _) => 6
  | .rdr _ _ (.sa _) => 7
  | .prv _ _ _ (.store _) => 8
  | .prv _ _ _ (.northPath _) => 9
  | .prv _ _ _ (.evenJog _) => 10
  | .prv _ _ _ (.evenDrop _) => 11
  | .prv _ _ _ (.oddRepair _) => 12
  | .prv _ _ _ (.returnPath _) => 13
  | .prv _ _ _ (.bridge _ _) => 14
  | .rdr _ _ (.guide .entrance) => 15
  | .rdr _ _ (.guide (.edge _)) => 16
  | .rdr _ _ (.guide .fork) => 17
  | .rdr _ _ .reset => 18
  | _ => 19

/-- The fields of a TRAVEL station label. -/
def fieldsTG : GLab → StationFields State
  | .rdr p x l => match l with
    | .lo nxt n => ⟨p, x, false, n, 0, nxt, .saSa2, 0⟩
    | .ln e => ⟨p, x, false, 0, e, false, .saSa2, 0⟩
    | .branch b' | .q b' | .d b' | .sa b' => ⟨p, x, false, 0, 0, b', .saSa2, 0⟩
    | .guide (.edge i) => ⟨p, x, false, 0, 0, false, .saSa2, i⟩
    | _ => ⟨p, x, false, 0, 0, false, .saSa2, 0⟩
  | .prv p s b l => match l with
    | .store e => ⟨p, s, b, 0, 0, false, e, 0⟩
    | .northPath n | .oddRepair n | .returnPath n => ⟨p, s, b, n, 0, false, .saSa2, 0⟩
    | .evenJog e | .evenDrop e => ⟨p, s, b, 0, e, false, .saSa2, 0⟩
    | .bridge k o => ⟨p, s, b, 0, k, o, .saSa2, 0⟩
    | _ => ⟨p, s, b, 0, 0, false, .saSa2, 0⟩

/-- The TRAVEL station label with constructor code `c` and fields `F`. -/
def buildTG : ℕ → StationFields State → GLab
  | 0, F => .rdr F.p F.x (.lo F.bit F.n)
  | 1, F => .rdr F.p F.x (.ln F.e)
  | 2, F => .rdr F.p F.x .bi
  | 3, F => .rdr F.p F.x .cp
  | 4, F => .rdr F.p F.x (.branch F.bit)
  | 5, F => .rdr F.p F.x (.q F.bit)
  | 6, F => .rdr F.p F.x (.d F.bit)
  | 7, F => .rdr F.p F.x (.sa F.bit)
  | 8, F => .prv F.p F.x F.b (.store F.se)
  | 9, F => .prv F.p F.x F.b (.northPath F.n)
  | 10, F => .prv F.p F.x F.b (.evenJog F.e)
  | 11, F => .prv F.p F.x F.b (.evenDrop F.e)
  | 12, F => .prv F.p F.x F.b (.oddRepair F.n)
  | 13, F => .prv F.p F.x F.b (.returnPath F.n)
  | 14, F => .prv F.p F.x F.b (.bridge F.e F.bit)
  | 15, F => .rdr F.p F.x (.guide .entrance)
  | 16, F => .rdr F.p F.x (.guide (.edge F.gi))
  | 17, F => .rdr F.p F.x (.guide .fork)
  | 18, F => .rdr F.p F.x .reset
  | _, F => .rdr F.p F.x .missing

/-- The TRAVEL station alphabet: no `missing`, no shear. -/
def okT : LL → Bool
  | .missing => false
  | .shear _ _ => false
  | _ => true

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR inLabR spellR routeR txR TR LoR WR HR luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-- The String tile of a route entry. -/
def rTile (p : Parity) (k : RouteKey) (en : EntR) : PhysicalTile 3 String :=
  relabel (spellR p k) en.t

end Tile.Construction.Passes.Lift.Lft1RouteOrient



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart nextLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR spellWR baseR spellR spellGR tagR routeSys luTileR luE eT eLo eW eH headE allE routeM mvS sh32 segG headM routeR txR TR LoR WR HR BR)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- Forget the context tags of a route label. -/
def untag (g : LR → String) : GR → String := fun x => g x.2.2

end

end Tile.Construction.Passes.Lift.PaintLiftRoute



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

/-- **The global reference system** (one-tile seed; only its receivers are
used). -/
def globSys : System 3 GLab :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPhG stockG (t0Tile .even ⟨0, by decide⟩)
    (mem_stockG_t0 _ _ t0_live)

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.PaintLiftCopy
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftCopy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_step copySpell copyTile copyStationPiece orderedPass setLastLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove ents exitCell exitTile t0Tile routeG readerTileL liftDriver tx lastOf)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- The sheared copy stations of a word, station `i` at `x = 32 i`. -/
def copyStationsAt (p : Parity) (j : Pass) (mu : Mode) : ℕ → List Bool → List SMove
  | _, [] => []
  | i, b :: w =>
      (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).map
          (tx (32 * (i : ℤ))) ++
        copyStationsAt p j mu (i + 1) w

/-- The source placement of a copy station at `x = 32 i`. -/
def shiftAt (i : ℕ) (m : SMove) : SMove :=
  (pos (m.1 0 + 32 * (i : ℤ)) (m.1 1) (m.1 2), m.2)

/-- The unsheared copy stations of a word, as `orderedPass` builds them. -/
def copyStationsRaw (p : Parity) (j : Pass) (mu : Mode) (i : ℕ) (bits : List Bool) :
    List SMove :=
  (bits.zipIdx i).flatMap fun x => (copyStationPiece p j mu x.1).map (shiftAt x.2)

/-- The copy spelling of the LIFT_1 route labels, with the pass's own launch. -/
def copyBase (p : Parity) (j : Pass) (mu : Mode) : LR → String
  | .launch => Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu
  | l => copySpell j mu (baseR p .D l)

section Lift3Launch

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell northPortSpell)

def luText (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++
    ":kLFT1.END.LFT1D,3]]]"

def luHead (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":k"

def luCopied3 (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kLFT.3,3]]]"

end Lift3Launch

end

end Tile.Construction.Passes.Lift.PaintLiftCopy



end

-- source: Tile.Construction.Passes.Lift.PaintLiftStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedStationPiece stationAt stationRun finalRouteKey)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellC tag relabel relabelMove ents stationL exitCell exitTile t0Tile routeG readerTileL tx lastOf parentC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (Low)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- The sheared stations of a word read from state `s`, station `i` at `x = 32 i`. -/
def stationsAt (p : Parity) : State → ℕ → List Bool → List SMove
  | _, _, [] => []
  | s, i, b :: w =>
      (shearedStationPiece p s b).map (tx (32 * (i : ℤ))) ++ stationsAt p (step s b) (i + 1) w

end

end Tile.Construction.Passes.Lift.PaintLiftStation



end

-- source: Tile.Construction.Passes.Lift.PaintLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- LIFT_2's first LU: the copy pass's reader LU at the opposite parity, mode
`mu = (k = T)`, spelled by the copy spelling. -/
def copyLU (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (mu : Bool) :
    PhysicalTile 3 String :=
  relabel (spellG2 j mu) (relabel (tag p identityState false) (readerTileL false .lu))

end

end Tile.Construction.Passes.Lift.PaintLiftPass



end

-- source: Tile.Construction.Passes.Delay.DepositLiftBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositLiftBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Select.StoreSpelling

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.row Tile.Construction.Passes.Lift.Lft1Control.stateName
  Tile.Construction.Passes.Lift.Lft1Control.sourceStateName Tile.Construction.Passes.Lift.Lft1Control.written Tile.Construction.Passes.Lift.Lft1Control.step
  Tile.Construction.Passes.Lift.Lft1Control.finalKey

/-- The source and each installed copy spelling have separating prefixes.
This predicate does not assert that arbitrary renamed strings are safe. -/
def SpellSafe (s : String) : Prop := PrefixHead s ∧
  ∀ (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode),
    PrefixHead (Tile.Construction.Passes.Lift.CopyFamily.copySpell j μ s)

def Stable (s : String) : Prop := ∃ pre rest,
  s = pre ++ rest ∧ PrefixHead pre ∧
    NoStartIn pre "LFT1.END.LFT1D" ∧ NoStartIn pre "LFT1D"

def loPrefix (p : Parity) : String := "c43-r1-north[north17[base,lo[" ++
  paritySpell p ++ "," ++ paritySpell p ++ ":k"

def resetPrefix (p : Parity) : String := "c43-r1-reset-start[" ++ paritySpell p ++ ","

def tailPrefix (p : Parity) : String := "c43-r1-reset-tail-fork[" ++ paritySpell p ++ "]#"

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

end Generic

def lftComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0Four.lftTagged.frame (Tile.Construction.Family.FrameAction.standard String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

end Tile.Construction.Passes.Delay.DepositLiftBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositTdmBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTdmBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → PrefixHead l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

def tdmComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0Four.tdmTagged.frame (Tile.Construction.Family.FrameAction.standard
      String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

end Tile.Construction.Passes.Delay.DepositTdmBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

def travelMode : Mode → Tile.Construction.Travel.TrvKey.Mode | .D => .D | .T => .T

def initialLU (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    PhysicalTile 3 String :=
  Tile.Construction.Travel.TrvReader.readerTile p (Tile.Construction.Travel.TrvControl.initial
      (travelMode μ)) false .lu

def renderedLU (r : Fin 4) (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile r (initialLU μ p)

def trvComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0Four.trvTagged.frame (Tile.Construction.Family.FrameAction.standard
      String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

def loPayload (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : String :=
  Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvSpelling.sourceStateName p s

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- A source label excludes every independently framed gate query. -/
def GateFree (s : String) : Prop := ∀ (k : Fin 4) (μ : Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (r : Fin 4),
  Tile.Construction.Labels.SourceSpell.frame s k ≠ Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r)

/-- All north roles except LO have a literal role prefix distinct from LO. -/
def NonLo : NorthPort → Prop | .lo _ _ _ => False | _ => True

/-- A tile whose downward face never receives a base gate. -/
def NoGateZm (t : PhysicalTile 3 String) : Prop :=
  ∀ μ p, t zm ≠ some (Tile.Construction.Family.F0DelayTagged.gateBase μ p)

def NoGatePiece (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ m ∈ xs, NoGateZm m.2

open Tile.Construction.Travel.TrvRoute

/-- A framed route tile has no downward gate receiver. -/
def FrameNoGateZm (t : PhysicalTile 3 String) : Prop :=
  ∀ (k : Fin 4) (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (r : Fin 4),
    (t zm).map (Tile.Construction.Frames.Frozen.label k) ≠
      some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))

def FrameNoGatePiece (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ m ∈ xs, FrameNoGateZm m.2

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.ReturnReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.PassRouteRun

/-- The source return channel includes the path wires and its inserted
second north17 bridge; bridge0 belongs to the preceding store segment. -/
def isReturnPathWire : Label → Bool
  | .north _ (.returnPath ..) => true
  | .north _ (.bridge _ n _) => n == (1 : Fin 2)
  | _ => false

def NoReturnPath (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (g : Label),
    isReturnPathWire g = true → t e ≠ some g

/-- Final terminal producer and its incoming predecessor, indexed uniformly. -/
def lastTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalMove 3 Label :=
  Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove μ p s b
    ⟨Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount p - 1,by cases p <;> decide⟩

def penultimateTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalMove 3 Label :=
  Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove μ p s b
    ⟨Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount p - 2,by cases p <;> decide⟩

end Tile.Construction.Passes.Delay.ReturnReceivers



end

-- source: Tile.Construction.Passes.Fup.G4CensusShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Fup.G4CensusReturn

open Tile.Construction.Passes.Fup.G4CensusStation

/-- The labels of a shear crossing of glue `g`. -/
def shearOf (g : LL) : List LL := (List.range 8).map (LL.shear g)

/-- The bridge labels of a consecutive pair. -/
def crossLabs (a b : MoveL) : List LL :=
  if crossesUpL a b then shearOf (crossedGlueL a true)
  else if crossesDownL a b then shearOf (crossedGlueL a false)
  else []

/-- The bridge labels of all consecutive pairs. -/
def bridgeLabs : List MoveL → List LL
  | a :: b :: rest => crossLabs a b ++ bridgeLabs (b :: rest)
  | _ => []

/-- The labels of the sheared moves: the erased tiles' and the bridges' (with repetition). -/
def labsAll (ms : List MoveL) : List LL := labsOf (segT none none ms) ++ bridgeLabs ms

/-- The labels of the sheared moves are exactly the list `L`. -/
def censusAll (ms : List MoveL) (L : List LL) : Bool :=
  (labsAll ms).all (fun x => L.contains x) && L.all (fun x => (labsAll ms).contains x)

/-- The shear labels of the station of shape `(p, b)`: its two crossings. -/
def stationShearLabs (p : Parity) (b : Bool) : List LL :=
  shearOf (.northPath (northShear b)) ++ shearOf (.returnPath (returnShearHole p b))

/-- **Every label of the station of shape `(p, b)`.** -/
def stationAllLabs (p : Parity) (b : Bool) : List LL := stationLabs p b ++ stationShearLabs p b

end Tile.Construction.Passes.Fup.G4CensusShear



end

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-- `L` is a LIFT_1 label received on `d`. -/
def RecvL (L : String) (d : Direction 3) : Prop :=
  (∃ γ, Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true ∧ spellG γ = L ∧ dirG γ = d) ∨
  (∃ (p : Parity) (k : RouteKey) (l : LR), Tile.Construction.Passes.Lift.SpellFaithful.Shallow l ∧
      spellR p k l = L ∧
    dirR (p, k, l) = d)

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

abbrev Pass := Tile.Construction.Passes.Lift.CopyFamily.Pass

abbrev Mode := Tile.Construction.Passes.Lift.CopyFamily.Mode

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-- Keep text has no character at which the proof-side scanner can start a token. -/
def NoHot (s : String) : Prop :=
  ∀ c ∈ s.toList, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~'

instance (s : String) : Decidable (NoHot s) := by
  unfold NoHot
  infer_instance

/-- This is a proof-side word grammar, not a replacement tile alphabet. -/
inductive Atom where
  | txt (s : String)
  | state (j : Pass)
  | key (j : Pass)
  | mode (mu : Mode)
  | trvHeader (mu : Mode)

def atomSpell : Atom → String
  | .txt s => s
  | .state j => Tile.Construction.Passes.Lift.CopyFamily.passName j
  | .key j => Tile.Construction.Passes.Lift.CopyFamily.passKey j
  | .mode mu => "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu
  | .trvHeader mu => if mu then "TRV.HT" else "TRV.HD"

def oldAtomSpell : Atom → String
  | .txt s => s
  | .state _ => "LFT1.END.LFT1D"
  | .key _ => "LFT1D"
  | .mode _ => ""
  | .trvHeader _ => "LFT1.END.LFT1D"

def GoodAtom : Atom → Prop
  | .txt s => NoHot s
  | _ => True

def GoodWord (w : List Atom) : Prop := ∀ a ∈ w, GoodAtom a

def paintWord (w : List Atom) : String :=
  Tile.Construction.Labels.ReplaceChunks.concat (w.map atomSpell)

def oldWord (w : List Atom) : String :=
  Tile.Construction.Labels.ReplaceChunks.concat (w.map oldAtomSpell)

/-- A total auxiliary decoder. Its role is only to compare actual source words.
It is not injective on arbitrary strings, and no such claim is made. -/
def unpaintChars : List Char → List Char
  | [] => []
  | c :: cs =>
    if c = 'L' then
      match cs with
      | 'F' :: 'T' :: '.' :: '2' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | 'F' :: 'T' :: '.' :: '3' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | 'F' :: 'T' :: '2' :: rest =>
          "LFT1D".toList ++ unpaintChars rest
      | 'F' :: 'T' :: '3' :: rest =>
          "LFT1D".toList ++ unpaintChars rest
      | rest => c :: unpaintChars rest
    else if c = 'T' then
      match cs with
      | 'R' :: 'V' :: '.' :: 'H' :: 'D' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | 'R' :: 'V' :: '.' :: 'H' :: 'T' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | rest => c :: unpaintChars rest
    else if c = '~' then
      match cs with
      | 'D' :: rest => unpaintChars rest
      | 'T' :: rest => unpaintChars rest
      | rest => c :: unpaintChars rest
    else c :: unpaintChars cs

termination_by xs => xs.length
decreasing_by all_goals simp_all <;> omega

def unpaint (s : String) : String := String.ofList (unpaintChars s.toList)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

def oldState : String := "LFT1.END.LFT1D"

def oldKey : String := "LFT1D"

inductive Piece where
  | state | key | txt (s : String)

def pieceStr (S K : String) : Piece → String
  | .state => S | .key => K | .txt s => s

def renderW (S K : String) (w : List Piece) : String :=
  concat (w.map (pieceStr S K))

def GoodP : Piece → Prop
  | .txt s => 0 < s.utf8ByteSize ∧ NoByte 76 s ∧ NoHot s
  | _ => True

def GoodW (w : List Piece) : Prop := ∀ x ∈ w, GoodP x

def Cold (s : String) : Prop := NoByte 76 s ∧ NoHot s

instance (s : String) : Decidable (Cold s) :=
  inferInstanceAs (Decidable (NoByte 76 s ∧ NoHot s))

def stateWord (head : String) (p : Parity) (tail : String) : List Piece :=
  [.txt ("c43-r1-north[north17[base," ++ head ++ paritySpell p ++ "," ++
    paritySpell p ++ ":k"), .state, .txt tail]

def transitionWord (root : String) (p : Parity) (b : Bool) (tail : String) : List Piece :=
  [.txt (root ++ paritySpell p ++ "," ++ paritySpell p ++ ":k"), .state,
   .txt ("," ++ bitSpell b ++ "," ++ bitSpell b ++ "," ++ paritySpell p ++ ":k"),
   .state, .txt tail]

def baseWord (p : Parity) (b : Bool) : LL → List Piece
  | .lo _ n => stateWord "lo[" p ("," ++ toString n ++ "]" ++ "]]")
  | .ln i => stateWord "ln[" p ("," ++ toString i.val ++ "]" ++ "]]")
  | .bi => stateWord "bi[" p ("]" ++ "]]")
  | .cp => stateWord "cp[" p ("]" ++ "]]")
  | .branch c => stateWord "branch[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .q c => stateWord "q[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .d c => stateWord "d[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .sa c => stateWord "sa[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .store e => transitionWord ("c43-r1-north[north17[base," ++ "store[") p b
      ("," ++ storeEdgeSpell e ++ "]" ++ "]]")
  | .northPath n => transitionWord ("c43-r1-north[north17[base," ++ "np[") p b
      ("," ++ toString n ++ "]" ++ "]]")
  | .evenJog i => transitionWord ("c43-r1-north[north17[base," ++ "even-jog[") p b
      ("," ++ toString i.val ++ "]" ++ "]]")
  | .evenDrop i => transitionWord ("c43-r1-north[north17[base," ++ "even-drop[") p b
      ("," ++ toString i.val ++ "]" ++ "]]")
  | .oddRepair n => transitionWord ("c43-r1-north[north17[base," ++ "odd-repair[") p b
      ("," ++ toString n ++ "]" ++ "]]")
  | .returnPath n => transitionWord ("c43-r1-north[north17[base," ++ "return[") p b
      ("," ++ toString n ++ "]" ++ "]]")
  | .bridge i out => transitionWord "c43-r1-north[north17[bridge," p b
      ("," ++ toString i.val ++ "," ++ (if out then "out" else "in") ++ "]]")
  | .guide .entrance =>
      [.txt ("c43-r1-guide-in[" ++ paritySpell p ++ ","), .state, .txt "]"]
  | .guide (.edge i) =>
      [.txt ("c43-r1-edge[guide," ++ paritySpell p ++ ","), .state,
       .txt ("," ++ toString i.val ++ "]")]
  | .guide .fork =>
      [.txt ("c43-r1-guide-fork[" ++ paritySpell p ++ ","), .state, .txt "]"]
  | .reset =>
      [.txt ("c43-r1-reset-start[" ++ paritySpell p ++ ","), .key, .txt "]"]
  | .shear _ _ | .missing => []

def keyedWord (family : String) (fields : List String) : List Piece :=
  [.txt ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]" ++ "#"),
   .key]

def routeBaseWord (p : Parity) : LR → List Piece
  | .resetStart =>
      [.txt ("c43-r1-reset-start[" ++ paritySpell p ++ ","), .key, .txt "]"]
  | .tailEdge i => keyedWord "edge" ["tail", paritySpell p, toString i]
  | .tailFork => keyedWord "reset-tail-fork" [paritySpell p]
  | .lowerStart first =>
      keyedWord "reset-lower" [paritySpell p, if first then "first" else "middle"]
  | .lowerEdge first i =>
      keyedWord "edge" ["lower", paritySpell p, if first then "first" else "middle", toString i]
  | .westIn => keyedWord "reset-west-in" [paritySpell p]
  | .westEdge i => keyedWord "edge" ["west", paritySpell p, toString i]
  | .westArrive => keyedWord "reset-arrive" [paritySpell p]
  | .upperStart => keyedWord "reset-upper" [paritySpell p]
  | .headEdge i => keyedWord "edge" ["head", paritySpell p, toString i]
  | .launch | .shear _ _ | .missing => []

def toAtom (j : Pass) : Piece → Atom
  | .state => .state j | .key => .key j | .txt s => .txt s

def copyAtoms (j : Pass) (mu : Mode) (w : List Piece) : List Atom :=
  w.map (toAtom j) ++ [.mode mu]

def shearWord (w : List Atom) (k : Nat) : List Atom :=
  [.txt "c43-r1-shear[lft,"] ++ w ++ [.txt ("," ++ toString k ++ "]")]

def stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) : LL → List Atom
  | .shear l k => shearWord (stationWord p j mu b l) k
  | .missing => [.txt "<missing-crossing>"]
  | l => copyAtoms j mu (baseWord p b l)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

def trvWord (p : Parity) (mu : Mode) : List Atom :=
  [.txt ("c43-r1-north[north17[base," ++ "lo[" ++ paritySpell p ++ "," ++
    paritySpell p ++ ":k"), .trvHeader mu,
   .txt ("," ++ toString (3 : Nat) ++ "]" ++ "]]")]

def launchWord (p : Parity) (j : Pass) (mu : Mode) : List Atom :=
  if j.val = 0 then copyAtoms 1 mu (baseWord p.flip false (.lo false 3))
  else trvWord p.flip mu

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

def routeWord (p : Parity) (j : Pass) (mu : Mode) : LR → List Atom
  | .launch => launchWord p j mu
  | .shear l k => shearWord (routeWord p j mu l) k
  | .missing => [.txt "<missing-crossing>"]
  | l => copyAtoms j mu (routeBaseWord p l)

def NoLaunch : LR → Prop
  | .launch => False
  | .shear l _ => NoLaunch l
  | _ => True

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

/-- Source-supported station and route labels. The station bit is coupled
to the actual identity-state output bit. -/
def StationFace (p : Parity) (b : Bool) (gamma : Tile.Construction.Passes.Lift.Lift1J.GLab) :
    Prop :=
  ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b b, ∃ e,
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag p
        Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t e =
      some gamma

def RouteFace (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) : Prop :=
  ∃ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE, ∃ e, en.t e = some l

def RecvCopy (L : String) (d : Direction 3) : Prop :=
  (∃ p j mu b gamma, StationFace p b gamma ∧
    Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma = L ∧
        Tile.Construction.Passes.Lift.Lift1J.dirG gamma = d) ∨
  (∃ p j mu l, RouteFace l ∧
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l = L ∧
    Tile.Construction.Passes.Lift.Lift1RouteJ.dirR (p, .D, l) = d)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

def GoodLabel : LR → Prop
  | .shear l _ => l ≠ .launch
  | _ => True

def TileGood (t : PhysicalTile 3 LR) : Prop :=
  ∀ e l, t e = some l → GoodLabel l

def YNoLaunch (t : PhysicalTile 3 LR) : Prop :=
  t yp ≠ some .launch ∧ t ym ≠ some .launch

def AllGood (xs : List MoveR) : Prop := ∀ m ∈ xs, TileGood m.2

def RawGood (xs : List MoveR) : Prop :=
  ∀ m ∈ xs, YNoLaunch m.2 ∧ TileGood m.2

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

abbrev SMove := Tile.Construction.Passes.Lift.Lift1J.SMove

def copyStationTile (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) : PhysicalTile 3 String :=
  relabel (spellG2 j mu)
    (relabel (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t)

def copyRouteTile (p : Parity) (j : Pass) (mu : Mode)
    (en : EntR) : PhysicalTile 3 String :=
  relabel (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) en.t

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

/-- Old source words contain no capital R. This excludes the scanner's TRV
patterns, including at state-field boundaries, without enumerating states. -/
def NoR (cs : List Char) : Prop := ∀ c ∈ cs, c ≠ 'R'

/-- A fixed prefix before any old tail. The tail restriction is essential:
the terminal T in LFT1T must not be followed by a new TRV token. -/
def Old (s : String) : Prop :=
  NoR s.toList ∧ ∀ tail, NoR tail →
    unpaintChars (s.toList ++ tail) = s.toList ++ unpaintChars tail

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

/-- Source support for all original LIFT1 station contexts. -/
def LiftStationFace (gamma : GLab) : Prop :=
  ∃ p s b en, en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b) ∧ ∃ e,
    relabel (tag p s b) en.t e = some gamma

/-- Original LIFT1 receiving labels with internally witnessed source faces. -/
def RecvLift (L : String) (d : Direction 3) : Prop :=
  (∃ gamma, LiftStationFace gamma ∧ Tile.Construction.Passes.Lift.Lift1J.spellG gamma = L ∧
      dirG gamma = d) ∨
  (∃ p k l, RouteFace l ∧ Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l = L ∧
      dirR (p,k,l) = d)

/-- Receiving directions on the full original LIFT1/COPY union. -/
def RecvLft (L : String) (d : Direction 3) : Prop := RecvLift L d ∨ RecvCopy L d

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

-- source: Tile.Construction.Passes.Delay.DepositTdnBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTdnBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Tdn.Core

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Head l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Head l

/-- The exact installed standard-frame and renderer for the TDN summand. -/
def tdnComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0.tdnTagged.frame (Tile.Construction.Family.FrameAction.standard
      String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

end Tile.Construction.Passes.Delay.DepositTdnBoundary



end

-- source: Tile.Construction.Passes.Fup.G4LabCensus
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4LabCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity LL MoveL stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templatesP templates0 stationTiles routeTiles faces bitDep tileBitDep)

open Tile.Construction.Passes.Fup.G4CensusReturn (Occ)

open Tile.Construction.Passes.Fup.G4CensusShear (stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (OccR routeLabs routeMoves)

/-- `x` is on some face of some template. -/
def OccF (x : FLab) (rs : List (List (Option FLab))) : Prop := ∃ r ∈ rs, some x ∈ r

/-- **The labels of the pass-`0` templates of parity `p`**, from the station and route censuses. -/
def flabsP (p : Parity) : List FLab :=
  (stationAllLabs p false).map (stL p false) ++
    ((stationAllLabs p true).map (stL p true)).filter bitDep ++
    routeLabs.map (rtL p)

end Tile.Construction.Passes.Fup.G4LabCensus



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRaw
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Out.BtermLiftJ (P dirs)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR spellWR baseR spellR txR TR LoR WR HR routeR tailPieceR tailForkTileR lowerPieceR westPieceR westTileR middleForkTileR headPieceR TB LoB WB HB Low)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- The unsheared tail block: the reset tail and the tail fork, frame `x = 31`. -/
def TBr : List MoveR := tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)]

/-- The unsheared lower path of a segment, frame `x = 31`. -/
def LoBr (first : Bool) : List MoveR := lowerPieceR first 31

/-- **The unsheared local route** over `n` stations: the tail block at the last
station, the segments (lower path, west chain, middle fork) at `32 i`, the head. -/
def rawR (n : ℕ) : List MoveR :=
  TBr.map (txR (32 * (n : ℤ) - 32)) ++
    (List.range n).reverse.flatMap (fun i =>
      (LoBr (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))) ++
    headPieceR

/-- A local label that is neither a shear bridge label nor the missing marker. -/
def cleanL : LR → Bool
  | .shear _ _ => false
  | .missing => false
  | _ => true

/-- Every face of the tile is blank or clean. -/
def cleanTile (t : PhysicalTile 3 LR) : Bool := dirs.all fun e => (t e).all cleanL

/-- No face of the tile carries the launch label. -/
def noLaunch (t : PhysicalTile 3 LR) : Bool := dirs.all fun e => decide (t e ≠ some LR.launch)

/-- The launch label is exactly on the `+z` face. -/
def launchZp (t : PhysicalTile 3 LR) : Bool :=
  dirs.all fun e => decide ((t e = some LR.launch) ↔ e = zp)

/-- The tiles of the raw route minus the head's last tile. -/
def rawInit (n : ℕ) : List MoveR :=
  TBr.map (txR (32 * (n : ℤ) - 32)) ++
    (List.range n).reverse.flatMap (fun i =>
      (LoBr (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))) ++
    headPieceR.dropLast

end

end Tile.Construction.Passes.Lift.PaintLiftRaw



end

-- source: Tile.Construction.Passes.Lift.PaintLiftGeom
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

/-- The table parity of a source parity: `even ↔ false`. -/
def tabOdd : Parity → Bool
  | .even => false
  | .odd => true

/-- The cell of a move, as a lattice point. -/
def cellOf {L : Type} (m : Position 3 × PhysicalTile 3 L) : Tile.Construction.Model.Scale.Pt :=
    P3 m.1

/-- The station shapes `(read, written)` of a word read from `s`. -/
def shapes (p : Parity) : State → List Bool → List (Bool × Bool)
  | _, [] => []
  | s, b :: w => (b, written s b) :: shapes p (step s b) w

/-- One segment block of the local route: the lower path (east-most or not)
and the west chain, shifted to station `i`. -/
def blk (first : Bool) (i : ℕ) : List MoveR := (LoR first ++ WR).map (txR (32 * (i : ℤ)))

end

end Tile.Construction.Passes.Lift.PaintLiftGeom



end


