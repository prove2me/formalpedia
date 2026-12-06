-- Prove2me | Definitions.hex_c7.hex_ef.Def_Tile_Construction_Select_GateKinds
-- name    : Tile_Construction_Select_GateKinds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:52:23.006802+00:00
-- url     : https://prove2.me/theorems/c7efb460-e16f-4d23-8229-8f66af685781
-- title:
--   Tile.Construction.Select.GateKinds
-- statement:
--   The even gate launch: who spells it, and which stock tile carries it.
--
--   Definition layer of module `Tile.Construction.Select.GateKinds` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/GateKinds.lean

import Definitions.hex_2d.hex_02.Def_Tile_Construction_Select_Codes_grp
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Checker.FiniteSingletonTrace (directions)

/-- The heads of the even spellings after `c43-r1-BF0`, separated from `P5`, but the
templates `5, 91, 92, 93`. -/
def headsE5 : List (List Char) :=
  [[':', 'e'], [':', 'g'], nbChars ++ ['b'], nbChars ++ ['c'], nbChars ++ ['d'],
    nbChars ++ ['e'], nbChars ++ ['l', 'n'], nbChars ++ ['l', 'o', '[', 'o'], nbChars ++ ['n'],
    nbChars ++ ['q'], nbChars ++ ['r'], nbChars ++ ['s'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r'],
    [':', 'r']]

/-- Every template of parity `odd` but the listed classes begins `c43-r1-BF0` and a head. -/
def tmplHeadsExcOK (odd : Bool) (heads : List (List Char)) (exc : List Nat) : Bool :=
  allIdx (fun c e => decide (c ∈ exc) ||
      match asciiDecode (e : Nat × Bool × String).2.2.toByteArray.data.toList with
      | none => false
      | some cs => headListOK heads cs) 0
    (if odd then oddTemplates else evenTemplates).toList

/-- Class `5` sits only on slot `0` with the source state or with the target state; no extra
carries class `5`; no row targets state `3`. -/
def gateCheck (D : Data) : Bool :=
  (shapes.all fun bb => allIdx (fun j x => (directions 3).all fun q =>
      match (x : Slot).2.1.face q with
      | some f => !decide (f.1 = 5) || (decide (j = 0) && decide (f.2 = [Sel.s])) ||
          decide (f.2 = [Sel.t])
      | none => true) 0 (D.slots bb.1 bb.2)) &&
  (D.extras.all fun v => (directions 3).all fun q =>
    match v q with
    | some L => !decide (L.1 = 5)
    | none => true) &&
  D.optTable.all (fun os => os.all fun o => !decide (o.2 = 3))

end Tile.Construction.Select.StoreSpelling


