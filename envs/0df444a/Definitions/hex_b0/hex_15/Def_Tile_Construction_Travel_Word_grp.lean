-- Prove2me | Definitions.hex_b0.hex_15.Def_Tile_Construction_Travel_Word_grp
-- name    : Tile_Construction_Travel_Word_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:44:48.192806+00:00
-- url     : https://prove2.me/theorems/b0158b62-1033-49a2-8627-e35376e05868
-- title:
--   Travel.Word and 7 more modules
-- statement:
--   Definition layer of 8 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Travel.TdnJOneTile`, `Tile.Construction.Travel.CopyTravelSeam`, `Tile.Construction.Travel.TrvRouteInverse`, `Tile.Construction.Travel.TrvStationInverse`, `Tile.Construction.Travel.OutTab`, `Tile.Construction.Travel.StepTab`, `Tile.Construction.Travel.Consistent`, `Tile.Construction.Travel.Word`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TdnJOneTile.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/CopyTravelSeam.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvRouteInverse.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvStationInverse.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/OutTab.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/StepTab.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/Consistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/Word.lean

import Definitions.hex_c3.hex_4f.Def_Tile_Construction_Travel_RouteOK
import Definitions.hex_9d.hex_a5.Def_Tile_Construction_Seed_MacroSeedWord_grp
import Definitions.hex_79.hex_de.Def_Tile_Checker_PackedTable
import Definitions.hex_11.hex_5f.Def_Tile_Construction_Chain_TdnBox_grp
import Definitions.hex_60.hex_b5.Def_Tile_Construction_Passes_Lift_Lift1JBase
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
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
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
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
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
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
import Mathlib.Tactic.Tauto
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

-- source: Tile.Construction.Travel.TdnJOneTile
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Travel.TdnJ

open Tile.ATAM Tile.Geometry

section OneTile

variable {d : ℕ} {L : Type*} [DecidableEq L]

/-- One tile at the origin. -/
def oneSeed (t : TileType d (GluePort L)) : RawAssembly d (GluePort L) :=
  fun q => if q = 0 then some t else none

theorem oneSeed_support (t : TileType d (GluePort L)) : (oneSeed t).support = {0} := by
  ext p
  simp [Configuration.support, oneSeed]

/-- **A system with a one-tile seed**, temperature one. -/
def oneTileSystem (ph : GluePhysics L) (T : Finset (TileType d (GluePort L)))
    (t : TileType d (GluePort L)) (ht : t ∈ T) : System d L where
  glue := ph
  tileSet := T
  seed := oneSeed t
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [oneSeed_support]
    exact Set.finite_singleton _
  seed_isAssembly := by
    rw [IsAssembly, oneSeed_support]
    refine ⟨Set.singleton_nonempty _, ?_⟩
    intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl
  seed_usesOnly := by
    intro p a hp
    simp only [oneSeed] at hp
    split_ifs at hp
    obtain rfl := Option.some.inj hp
    exact ht
  seed_stable := stable_one_of_bindingConnected (by
    rw [BindingConnected, oneSeed_support]
    intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl)

end OneTile

end Tile.Construction.Travel.TdnJ



end

-- source: Tile.Construction.Travel.CopyTravelSeam
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Travel.CopyTravelSeam

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zp zm)

open Tile.Checker.FiniteSingletonTrace

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

end Tile.Construction.Travel.CopyTravelSeam



end

end

-- source: Tile.Construction.Travel.TrvRouteInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Role Port Phase)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inOK isPriv)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

end Tile.Construction.Travel.TrvRouteInverse



end

-- source: Tile.Construction.Travel.TrvStationInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Role Port)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inOK isPriv)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

end Tile.Construction.Travel.TrvStationInverse



end

-- source: Tile.Construction.Travel.OutTab
section

set_option autoImplicit false

namespace Tile.Construction.Travel.PackedTables

open Tile.Checker.PackedTable

/-- Leaves 0 … 0 of the packed table `outTab`. -/
noncomputable def outTabTree : NTree :=
  (.leaf 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaaaaaaa2aaaaaaeaaaaaaa2aaaaaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaa8a88aaaaaaaa2aaaaaaaaaaa2aaaaaaaaaaaaaaaaaaaaaa2aaaa2aaaaaaaaaa2aaaaaaaaaaaaaaaaaa9aaa9aaaaaaaaaaaa2aaaaaaabaaaaaaaaaaaaaaaaaaaaaaaaaaaa0aaaaa)

/-- `outTab (2 * s + b)`: the bit the station writes (the Mealy output). -/
noncomputable def outTab : Packed :=
  ⟨outTabTree, 1, 1, 65536, 2⟩

end Tile.Construction.Travel.PackedTables



end

-- source: Tile.Construction.Travel.StepTab
section

set_option autoImplicit false

namespace Tile.Construction.Travel.PackedTables

open Tile.Checker.PackedTable

/-- Leaves 0 … 0 of the packed table `stepTab`. -/
noncomputable def stepTabTree : NTree :=
  (.leaf 0x3dcf75194659dc96d9b6650a223c8f5b956699397a1e87553759c7e01c77104415b8f83b57a74d8601d2a651933d4f5651ab59c6401d5a2bcaf1111c651683b4ed01d9501dcc01dd4651b85b8bf5b85226c9b31cc759cb8651cf59d286f5bd789e23b4c2541b76502a6519c59cfa7a97f290a4665dc650a72b0ac759d680e03745f55ba0101d7765189651a701c7b59c66468bc01cc122c8b651305b9655b9873cdaa59c21651f601d707a95947d133f8fe8005e59dde5b8505b84f5b9f9611847d1f43d42d01c27195fb59cc05b8343286a3287c7a87659ca6650585b84b7a5e91304c5b97e5b9966796a491546f48c7a8a37a8487a86e6517b2549501c2e489225b83a650dc3fd750f83e59dfc4812059db3094f45b96e5b9ef6a97859cdf6504359c684310c57c845b96f72120065ea4096e2cc6b59d38330dd3b45901da0329e8168b701cd559c143888a59d363b5042a09a5b89401c0539dbd244916514d59da252cb101d1b388e23a96e59cc5651a859c9859d672196101df401c9f01d0b7a91e5b9987a9ea358d659cec7a80d5b8716398e01deb3b52659d625b8ef59d0e6a5a95b971650293b54a650d05b9b259c26651343b55241d0701c06701c06793b01d0d59d925b83701dac59cc301dc6241f759c317a91101d90200804ed3b59c7967dea59dbe3b50c5b94e5b95d59c106515e01d2b01cd158561028b46149044951484b23956e5b8636d5826a40f5b9d82148559cae6513e5b9916518c6509901dcd398426a9aa01c001e91f0300c745d101c1d3b45d01c885b16c4e93a01df224892651107208f59da45314c01c7f5289b650202198415c57329b45d1745b83b1745d40de36501f01cce651c459d010fc3f59d4901c3d650d701c5301cb6529cb59d42459fe01c873d8f601cf732917650b05b9085f44a6503259cda514aa775dd36cdb3c89c3b5e959d2701de03282459d475b91901c0716a025281559c546502c45d173b4fe329f859d8a329c05b83501dff32818651c5500ad328176f1255b94314c537a8164e9043f5095b9417c5f16508e4850f79de759c226513f1c96e01c400ad8d59dd759c676504d01d3c15456605816699a650133ad9711dea43d0f01c03651577a99d59d647a87d219ee3c4f106c1b0601805c177a8a141505650fb054155a96a529e71e07817cd45b8d2491247a8d924c931244959dae6ec3301d063283f5b9ad2f4d3651e5665993b5c85b8823b59e09024651e45b88d720f14c5c301d2d739ce5b85c27544384bb3294c01de659ddb01c1101cc601c451645901d155b98f59c287cdf301dda01ce0378ba6515b650ee01dd901df0694811bd3259d355018e48d23650515b59f2a50001ca56504e3b56c390a001cfc651fd3891d5715c240903294f59cc459d69651ba59c382291d16cb9651b972dcb01cf9651b162cc847d1f2581a329ce7a9c759cd85b93d6513301c01789603b41e01d9a59cbe328853b50501c2f5b94801dc17b9ee6787c2edea5988359dbf5b98059c9759c895b8235b9c26559559c395ad6b802003b48633ccf59cc9651633b5005b8cd53d4f01ce96517201c610bc2f6509e5b9e159da159dec60d2f2dcb759d7c59c7459da359c6d741795b9ca1cd180d9fa748306512c3b4605b92e7b5ed5b8ab5b84602d53650626bc121d47501d9b59d887a973450b55b90a5b9df01c04650e301c0201c701a86a4a52901c6c01c692a4a901ccb3c0e85b9767e1f86503c6c00e3b41c6d1b41f07c338ce7218172107554075600701c0701806014050100400c03008020040100000)

/-- `stepTab (2 * s + b)`: the state after state `s` reads bit `b`. -/
noncomputable def stepTab : Packed :=
  ⟨stepTabTree, 1, 10, 6553, 1024⟩

end Tile.Construction.Travel.PackedTables



end

-- source: Tile.Construction.Travel.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

noncomputable section

/-- The point map of the installed +7 shear. -/
def shearCell (c : Pt) : Pt :=
  (c.1,c.2.1,c.2.2 + if 13 ≤ c.2.1 then 7 else 0)

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

end

end Tile.Construction.Travel.Consistent



end

-- source: Tile.Construction.Travel.Word
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Word

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms postSyms sTarget)

open Tile.Construction.Travel.RouteOK (bitS sS eS dS ctrSyms trvWord trvWord0 symBits ctrOf anyW Stage StageOK TailOK PostSafe tRun modeAt prog exitKey PK Ctr)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedCounters pad5)

open Tile.Construction.Travel.TrvKey (Key Mode)

open Tile.Construction.Travel.TrvControl (finalKey initial FinalKey)

/-- Carried-word symbols as TRAVEL symbols (§1.4, by cases; the last three are
`Tile.Construction.Select.Select.enc` read as six fields). -/
def toT : Tile.Construction.Passes.Out.CarriedWord.Sym → List Tile.Construction.Travel.RouteOK.Sym
  | .cnt b a => [bitS b, bitS a]
  | .S st => [sS st]
  | .P x => [bitS x]
  | .D x => [dS x]
  | .E => [eS]
  | .B st dg => [⟨false, false, true, true, st, dg⟩]
  | .SEG l => [⟨false, true, false, false, l, false⟩]
  | .flag m em t => [⟨true, decide (m ≠ Mark.n), decide (m = Mark.f), em, t, false⟩]

theorem cw_cbSyms_append (ss : Option ℕ) : ∀ (i : ℕ) (a b : List (List (Bool × Bool))),
    Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i (a ++ b) =
      Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i a ++
          Tile.Construction.Passes.Out.CarriedWord.cbSyms ss (i + a.length) b
  | i, [], b => by simp [Tile.Construction.Passes.Out.CarriedWord.cbSyms]
  | i, c :: a, b => by
      simp only [List.cons_append, Tile.Construction.Passes.Out.CarriedWord.cbSyms,
          cw_cbSyms_append ss (i + 1) a b,
        List.length_cons, List.append_assoc]
      rw [show i + 1 + a.length = i + (a.length + 1) by omega]

/-- The TRAVEL tail of a rendered word: `B0 · records · S · P · S · E`. -/
def trvTail (c : Content) (mk : Marks) : List Tile.Construction.Travel.RouteOK.Sym :=
  ((Tile.Construction.Passes.Out.CarriedWord.Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) ::
    recsFrom c mk 1 c.n) ++ postSyms c).flatMap toT

/-- Record-body symbols. -/
def RecSym : Tile.Construction.Passes.Out.CarriedWord.Sym → Prop
  | .B _ _ => True
  | .SEG _ => True
  | .flag _ _ _ => True
  | _ => False

theorem recSym_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    ∀ s ∈ flagSyms L em t i ms, RecSym s
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro s hs
      simp only [flagSyms, List.mem_cons] at hs
      rcases hs with rfl | hs
      · trivial
      · exact recSym_flagSyms L em t (i + 1) ms s hs

theorem recSym_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (d : Fin 4) : ∀ s ∈ segSyms c live em t r d, RecSym s := by
  intro s hs
  simp only [segSyms, List.mem_cons] at hs
  rcases hs with rfl | hs
  · trivial
  · exact recSym_flagSyms _ _ _ _ _ s hs

theorem recSym_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    ∀ s ∈ recsFrom c mk r k, RecSym s
  | 0, _ => by simp [recsFrom]
  | k + 1, r => by
      intro s hs
      simp only [recsFrom, recSyms, segsOf, List.mem_append, List.mem_cons] at hs
      rcases hs with (rfl | hs) | hs
      · trivial
      · rcases hs with ((hs | hs) | hs) | hs <;> exact recSym_segSyms _ _ _ _ _ _ s hs
      · exact recSym_recsFrom c mk k (r + 1) s hs

theorem postSafe_toT (s : Tile.Construction.Passes.Out.CarriedWord.Sym) (h1 : s ≠ .E)
    (h2 : s ≠ .S true) :
    PostSafe (toT s) := by
  intro x hx
  cases s with
  | cnt b a =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> cases b <;> cases a <;> decide
  | S st =>
      cases st
      · simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; decide
      · exact absurd rfl h2
  | P y =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases y <;> decide
  | D y =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases y <;> decide
  | E => exact absurd rfl h1
  | B st dg =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases st <;> cases dg <;> decide
  | SEG l =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases l <;> decide
  | flag m em t =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases m <;> cases em <;> cases t <;> decide

theorem postSafe_flatMap (l : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (h : ∀ s ∈ l, s ≠ .E ∧ s ≠ .S true) :
    PostSafe (l.flatMap toT) := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
  exact postSafe_toT s (h s hs).1 (h s hs).2 x hx

/-- **The tail is accepted by the `post` phase** (the `tail` field of `StageOK`). -/
theorem tailOK_trvTail (c : Content) (mk : Marks) : TailOK (trvTail c mk) := by
  refine ⟨((Tile.Construction.Passes.Out.CarriedWord.Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) ::
      recsFrom c mk 1 c.n) ++ Tile.Construction.Passes.Out.CarriedWord.Sym.S false ::
        (c.probe.map Tile.Construction.Passes.Out.CarriedWord.Sym.P ++
            [Tile.Construction.Passes.Out.CarriedWord.Sym.S false])).flatMap toT, [], ?_, ?_⟩
  · simp only [trvTail, postSyms, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · apply postSafe_flatMap
    intro s hs
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | hs) | rfl | ⟨y, _, rfl⟩ | rfl
    · exact ⟨by simp, by simp⟩
    · have := recSym_recsFrom c mk c.n 1 s hs
      refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact this
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩

/-- The counter values of chain `k` (`Tile.Construction.Model.Scale.counters` at the fixed
widths). -/
def chainVals (N k : ℕ) : List ℕ :=
  Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
      (Tile.Construction.Model.Scale.widths N).2 k

/-- The zero-based slot of stage `j` of chain `k`. -/
def slot (k j : ℕ) : ℕ := sTarget k + j

/-- The stored value of stage `j` of chain `k` (the slot of `seedCounters`). -/
def stageVal (N k j : ℕ) : ℕ := (seedCounters N).getD (slot k j) 0

/-- A counter with its working digits spent. -/
def spentC (s : Ctr) : Ctr := s.map fun x => (x.1, false)

/-- The pristine digits of the current slot. -/
def pbOf (N k j : ℕ) : List Bool := ((seedCB N).getD (slot k j) []).map Prod.fst

/-- The counters before the current slot: those before the chain unchanged, the chain's
earlier stages spent. -/
def preCB (N k j : ℕ) : List Ctr :=
  (seedCB N).take (sTarget k) ++ (((seedCB N).drop (sTarget k)).take j).map spentC

/-- The counters after the current slot. -/
def postCB (N k j : ℕ) : List Ctr := (seedCB N).drop (slot k j + 1)

/-- The counter block of stage `j` with current value `u` (the paper's `C(j, V_j - u)`). -/
def stageCB (N k j u : ℕ) : List Ctr := preCB N k j ++ ctrOf (pbOf N k j) u :: postCB N k j

/-- The `Tile.Construction.Travel.RouteOK` stage of stage `j` of chain `k`. -/
def stageOf (c : Content) (mk : Marks) (N k j : ℕ) : Stage :=
  ⟨c.dig.1, c.dig.2, preCB N k j, pbOf N k j, postCB N k j, trvTail c mk⟩

/-- **The stage word `W_j(q)`** of pass `q` of stage `j`. -/
def stageWord (c : Content) (mk : Marks) (N k j q : ℕ) : List Bool :=
  true :: bits (render { c with cb := stageCB N k j (stageVal N k j - q) }
    { mk with sstar := some (slot k j) })

theorem chain_shape (N k : ℕ) :
    (sTarget k = 0 ∧ (chainVals N k).length = 2 ∧ Tile.Construction.Chain.Word.chainLast k = 1) ∨
    (sTarget k = 5 ∧ (chainVals N k).length = 3 ∧ Tile.Construction.Chain.Word.chainLast k = 7) ∨
    (sTarget k = 10 ∧ (chainVals N k).length = 5 ∧ Tile.Construction.Chain.Word.chainLast k =
        14) := by
  rcases k with _ | _ | k
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

theorem seedCB_length (N : ℕ) : (seedCB N).length = 15 := by
  simp [seedCB, Tile.Construction.Seed.MacroSeedWord.seedCounters_length]

theorem slot_lt (N k j : ℕ) (hj : j < (chainVals N k).length) : slot k j < 15 := by
  unfold slot
  rcases chain_shape N k with h | h | h <;> omega

theorem stageVal_eq_chain (N k j : ℕ) (hj : j < (chainVals N k).length) :
    stageVal N k j = (chainVals N k).getD j 0 := by
  rcases k with _ | _ | k
  · have : j < 2 := hj
    interval_cases j <;> rfl
  · have : j < 3 := hj
    interval_cases j <;> rfl
  · have : j < 5 := hj
    interval_cases j <;> rfl

theorem stageVal_pos (N k j : ℕ) (hj : j < (chainVals N k).length) : 0 < stageVal N k j := by
  rw [stageVal_eq_chain N k j hj]
  have hh := Tile.Construction.Model.Scale.passRows_add_le_height N
      (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2
  rcases k with _ | _ | k
  · have : j < 2 := hj
    interval_cases j <;> simp [chainVals, Tile.Construction.Model.Scale.counters] <;> omega
  · have : j < 3 := hj
    interval_cases j <;> simp [chainVals, Tile.Construction.Model.Scale.counters] <;> omega
  · have : j < 5 := hj
    interval_cases j <;> simp [chainVals, Tile.Construction.Model.Scale.counters] <;> omega

theorem mem_pad5 {l : List ℕ} {v : ℕ} (h : v ∈ pad5 l) : v ∈ l ∨ v = 0 := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_replicate.mp h).2

theorem counters_le (N v k : ℕ)
    (h : v ∈ Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
        (Tile.Construction.Model.Scale.widths N).2 k) :
    v ≤ 2 * Tile.Construction.Model.Scale.height N (Tile.Construction.Model.Scale.widths N).1
        (Tile.Construction.Model.Scale.widths N).2 + 1 - Tile.Construction.Model.Scale.passRows
        N := by
  have hh := Tile.Construction.Model.Scale.passRows_add_le_height N
      (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2
  rcases k with _ | _ | k
  · simp only [Tile.Construction.Model.Scale.counters, List.mem_cons, List.not_mem_nil, or_false]
      at h
    rcases h with rfl | rfl <;> omega
  · simp only [Tile.Construction.Model.Scale.counters, List.mem_cons, List.not_mem_nil, or_false]
      at h
    rcases h with rfl | rfl | rfl <;> omega
  · simp only [Tile.Construction.Model.Scale.counters, List.mem_cons, List.not_mem_nil, or_false]
      at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem seedCounters_le (N v : ℕ) (hv : v ∈ seedCounters N) :
    v ≤ Tile.Construction.Model.Scale.maxCounter N (Tile.Construction.Model.Scale.widths N).1
        (Tile.Construction.Model.Scale.widths N).2 := by
  rw [Tile.Construction.Model.Scale.maxCounter_eq]
  have hv' : v ∈ pad5 (Tile.Construction.Model.Scale.counters N
      (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2 0) ++
      pad5 (Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
          (Tile.Construction.Model.Scale.widths N).2 1) ++
      pad5 (Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
          (Tile.Construction.Model.Scale.widths N).2 3) := hv
  rcases List.mem_append.mp hv' with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases mem_pad5 h with h | rfl
      · exact counters_le N v 0 h
      · exact Nat.zero_le _
    · rcases mem_pad5 h with h | rfl
      · exact counters_le N v 1 h
      · exact Nat.zero_le _
  · rcases mem_pad5 h with h | rfl
    · exact counters_le N v 3 h
    · exact Nat.zero_le _

theorem seedCounters_lt (N i : ℕ) :
    (seedCounters N).getD i 0 < 2 ^ (Tile.Construction.Model.Scale.widths N).1 := by
  have hW := (Tile.Construction.Model.Scale.widths_spec N).1
  have hle : (seedCounters N).getD i 0 ≤
      Tile.Construction.Model.Scale.maxCounter N (Tile.Construction.Model.Scale.widths N).1
          (Tile.Construction.Model.Scale.widths N).2 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (seedCounters N)[i]? with
    | none => simp
    | some v => exact seedCounters_le N v (List.mem_of_getElem? h)
  calc (seedCounters N).getD i 0
      < 2 ^ Nat.size (Tile.Construction.Model.Scale.maxCounter N
          (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2) :=
        lt_of_le_of_lt hle (Nat.lt_size_self _)
    _ ≤ 2 ^ (Tile.Construction.Model.Scale.widths N).1 := by
        apply Nat.pow_le_pow_right (by norm_num)
        exact le_of_le_of_eq (le_max_right 1 _) hW.symm

theorem ctrOf_padded : ∀ (w v : ℕ),
    ctrOf (Tile.Construction.Model.Params.paddedBitsLE w v) v =
        (Tile.Construction.Model.Params.paddedBitsLE w v).map fun b => (b, b)
  | 0, _ => rfl
  | w + 1, v => by
      simp only [Tile.Construction.Model.Params.paddedBitsLE, ctrOf, List.map_cons,
          ctrOf_padded w (v / 2)]

theorem seedCB_getD (N i : ℕ) (hi : i < 15) :
    (seedCB N).getD i [] =
      (Tile.Construction.Model.Params.paddedBitsLE (Tile.Construction.Model.Scale.widths N).1
          ((seedCounters N).getD i 0)).map
        fun b => (b, b) := by
  have hl : i < (seedCounters N).length := by
      rw [Tile.Construction.Seed.MacroSeedWord.seedCounters_length]; exact hi
  simp only [seedCB, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some]

theorem pbOf_eq (N k j : ℕ) (hs : slot k j < 15) :
    pbOf N k j = Tile.Construction.Model.Params.paddedBitsLE
        (Tile.Construction.Model.Scale.widths N).1 (stageVal N k j) := by
  simp only [pbOf, seedCB_getD N _ hs, List.map_map, stageVal]
  conv_rhs => rw [← List.map_id (Tile.Construction.Model.Params.paddedBitsLE _ _)]
  rfl

/-- The current slot of `seedCB` is the counter of its stored value. -/
theorem seedCB_slot (N k j : ℕ) (hs : slot k j < 15) :
    (seedCB N).getD (slot k j) [] = ctrOf (pbOf N k j) (stageVal N k j) := by
  rw [pbOf_eq N k j hs, ctrOf_padded, seedCB_getD N _ hs]
  rfl

theorem preCB_length (N k j : ℕ) (hs : slot k j < 15) : (preCB N k j).length = slot k j := by
  have := seedCB_length N
  simp only [preCB, slot] at hs ⊢
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop, this]
  omega

theorem postCB_length (N k j : ℕ) : (postCB N k j).length = 15 - (slot k j + 1) := by
  simp [postCB, seedCB_length]

theorem getD_eq_getElem' {l : List Ctr} {i : ℕ} (h : i < l.length) : l.getD i [] = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **StageOK on canonical content.** -/
theorem stageOK_canonical (c : Content) (mk : Marks) (N k j : ℕ)
    (hj : j < (chainVals N k).length) : StageOK (stageOf c mk N k j) (stageVal N k j) := by
  have hs := slot_lt N k j hj
  refine ⟨?_, ?_, ?_, tailOK_trvTail c mk⟩
  · show (preCB N k j).length < 15
    rw [preCB_length N k j hs]; exact hs
  · show (preCB N k j).length + 1 + (postCB N k j).length = 15
    rw [preCB_length N k j hs, postCB_length]; omega
  · show stageVal N k j < 2 ^ (pbOf N k j).length
    rw [pbOf_eq N k j hs, Tile.Construction.Model.Params.paddedBitsLE_length]
    exact seedCounters_lt N _

end Tile.Construction.Travel.Word



end


