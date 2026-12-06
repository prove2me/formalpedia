-- Prove2me | Definitions.hex_fe.hex_67.Def_Tile_Construction_FrameZero_ReaderDrop_grp
-- name    : Tile_Construction_FrameZero_ReaderDrop_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:53:10.476011+00:00
-- url     : https://prove2.me/theorems/fe67eb86-168b-46cd-84cf-ef0b05660fe8
-- title:
--   FrameZero.ReaderDrop and 6 more modules
-- statement:
--   Definition layer of 7 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.FrameZero.InertCheck`, `Tile.Construction.FrameZero.ProbeTailOwnClass`, `Tile.Construction.FrameZero.ApexSeamBFFree`, `Tile.Construction.FrameZero.ProbeSemantics`, `Tile.Construction.FrameZero.DropRoute`, `Tile.Construction.FrameZero.Lo3Drop`, `Tile.Construction.FrameZero.ReaderDrop`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/InertCheck.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeTailOwnClass.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ApexSeamBFFree.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeSemantics.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/DropRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/Lo3Drop.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ReaderDrop.lean

import Definitions.hex_2d.hex_c4.Def_Tile_Construction_Prefix_DropSource
import Definitions.hex_cc.hex_ca.Def_Tile_Construction_Family_ProbeTailOwnStrings
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Lean
import Lean.Elab.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Basic
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

-- source: Tile.Construction.FrameZero.InertCheck
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BInert

/-- `c43-r1-BF`. -/
def bfLit : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F']

/-- The sixteen framed `FUP`/`LFT` launch labels of the four SELECT sides, as characters. -/
def launchChars : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '0', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '0', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '1', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']', '@', 'F', '3'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']', '@', 'F', '3'],
    ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '1', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']', '@', 'F', '3'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']', '@', 'F', '3'],
    ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '2', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']', '@', 'F', '2'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']', '@', 'F', '2'],
    ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '2', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']', '@', 'F', '2'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']', '@', 'F', '2'],
    ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '3', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']', '@', 'F', '1'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']', '@', 'F', '1'],
    ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '3', ':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'F', 'U', 'P', '.', '1', ',', '3', ']', ']', ']', '@', 'F', '1'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T', '1', '.', 'H', ',', '3', ']', ']', ']', '@', 'F', '1']]

end Tile.Construction.FrameZero.Z10BInert



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- The fine heads of the PROBE labels (`Tile.Construction.Prefix.ProbeReader.labelSpell`), both
parities: role, parity, the state-name root `PROBE6.`; the reset keys `continue`, `terminal`,
`dormant-PROBE6.` (the same list as `OwnedFamTailSepA.HProbe`, restated: that module
sits on the installed catalogue). -/
def HProbe : List String :=
  [ "c43-r1-north[north17[base,lo[o,o:kPROBE6.",
    "c43-r1-north[north17[base,ln[o,o:kPROBE6.",
    "c43-r1-north[north17[base,bi[o,o:kPROBE6.",
    "c43-r1-north[north17[base,cp[o,o:kPROBE6.",
    "c43-r1-north[north17[base,branch[o,o:kPROBE6.",
    "c43-r1-north[north17[base,q[o,o:kPROBE6.",
    "c43-r1-north[north17[base,d[o,o:kPROBE6.",
    "c43-r1-north[north17[base,sa[o,o:kPROBE6.",
    "c43-r1-north[north17[base,store[o,o:kPROBE6.",
    "c43-r1-north[north17[base,np[o,o:kPROBE6.",
    "c43-r1-north[north17[base,even-jog[o,o:kPROBE6.",
    "c43-r1-north[north17[base,even-drop[o,o:kPROBE6.",
    "c43-r1-north[north17[base,odd-repair[o,o:kPROBE6.",
    "c43-r1-north[north17[base,return[o,o:kPROBE6.",
    "c43-r1-north[north17[bridge,o,o:kPROBE6.",
    "c43-r1-guide-in[o,PROBE6.",
    "c43-r1-edge[guide,o,PROBE6.",
    "c43-r1-guide-fork[o,PROBE6.",
    "c43-r1-reset-start[o,continue]",
    "c43-r1-reset-start[o,terminal]",
    "c43-r1-reset-start[o,dormant-PROBE6.",
    "c43-r1-north[north17[base,lo[e,e:kPROBE6.",
    "c43-r1-north[north17[base,ln[e,e:kPROBE6.",
    "c43-r1-north[north17[base,bi[e,e:kPROBE6.",
    "c43-r1-north[north17[base,cp[e,e:kPROBE6.",
    "c43-r1-north[north17[base,branch[e,e:kPROBE6.",
    "c43-r1-north[north17[base,q[e,e:kPROBE6.",
    "c43-r1-north[north17[base,d[e,e:kPROBE6.",
    "c43-r1-north[north17[base,sa[e,e:kPROBE6.",
    "c43-r1-north[north17[base,store[e,e:kPROBE6.",
    "c43-r1-north[north17[base,np[e,e:kPROBE6.",
    "c43-r1-north[north17[base,even-jog[e,e:kPROBE6.",
    "c43-r1-north[north17[base,even-drop[e,e:kPROBE6.",
    "c43-r1-north[north17[base,odd-repair[e,e:kPROBE6.",
    "c43-r1-north[north17[base,return[e,e:kPROBE6.",
    "c43-r1-north[north17[bridge,e,e:kPROBE6.",
    "c43-r1-guide-in[e,PROBE6.",
    "c43-r1-edge[guide,e,PROBE6.",
    "c43-r1-guide-fork[e,PROBE6.",
    "c43-r1-reset-start[e,continue]",
    "c43-r1-reset-start[e,terminal]",
    "c43-r1-reset-start[e,dormant-PROBE6." ]

/-- The heads of the PROBE reset ports other than the PROBE labels
(`Tile.Construction.Prefix.ProbeResetLN`): the serial edges of the five phases and the bridge, the
fork and column ports, the R2 port. -/
def HReset : List String :=
  [ "c43-r1-edge[tail,",
    "c43-r1-edge[lower,",
    "c43-r1-edge[west,",
    "c43-r1-edge[head,",
    "c43-r1-edge[bridge,",
    "c43-r1-reset-tail-fork[",
    "c43-r1-reset-lower[",
    "c43-r1-reset-west-in[",
    "c43-r1-reset-arrive[",
    "c43-r1-reset-upper[",
    "c43-r1-r2-port[]" ]

/-- **The exposed P5 label class**: the labels under a PROBE head or a reset head. -/
def HP5 : List String := HProbe ++ HReset

/-- The class predicate, closed under appending (frame suffixes, side tags). -/
abbrev P5Cls (ℓ : String) : Prop := HeadIn HP5 ℓ

end Tile.Construction.FrameZero.ProbeTailOwnClass



end

-- source: Tile.Construction.FrameZero.ApexSeamBFFree
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The CBP namespace head `c43-r1-BF`, as characters. -/
abbrev bfChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F']

theorem oldFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (oldFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

theorem not_prefix_of_take9 (l : String)
    (h : (some l).all (fun l => l.toList.take 9 != bfChars) = true) :
    ¬ bfChars <+: l.toList := by
  intro hp
  simp only [Option.all_some, bne_iff_ne, ne_eq] at h
  apply h
  exact (List.prefix_iff_eq_take.mp hp).symm

/-- **No face of a deleted key is in the CBP namespace.** -/
theorem oldFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : oldFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := oldFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ProbeSemantics
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeSemantics

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

/-- The appended station singleton is indexed by the length of its semantic prefix. -/
def stationPrefix (p : Parity) (s : State) (b : Bool) :=
  nativePiece p s b ++ Tile.Construction.Prefix.ProbeGuide.guidePiece p (step s b).2

/-- Index of the actual source fork, independent of generated row numbers. -/
def finalForkIndex (p : Parity) (s : State) (b : Bool) :
    Fin (stationPiece p s b).length :=
  ⟨(stationPrefix p s b).length, by simp [stationPrefix, stationPiece]⟩

def forkPrefix : Option Label → Bool
  | none => false
  | some l => (labelSpell l).startsWith "c43-r1-guide-fork["

def terminalPort : Option Label → Bool
  | none => false
  | some l => (labelSpell l).startsWith "c43-r1-reset-start[" &&
      (labelSpell l).endsWith ",terminal]"

open Tile.Construction.Prefix.ProbeStore Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeStationShift

def NoReset (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (k : ResetKey), t e ≠ some (.resetStart p k)

/-- Terminal selection is an occurrence property: final source singleton and
semantic successor `.done true`. It does not claim uniqueness in physical stock. -/
def IsTerminalStationRole (i : Tile.Construction.Prefix.ProbeFamily.StationIndex) : Prop :=
  i.2 = finalForkIndex i.1.1 i.1.2.1 i.1.2.2 ∧
    (step i.1.2.1 i.1.2.2).2 = .done true

end Tile.Construction.FrameZero.ProbeSemantics



end

-- source: Tile.Construction.FrameZero.DropRoute
section

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- Exactly one translated/relabelled summand of passTiles. -/
def stationBlock (ox y : Int) (i : Nat) (b : Bool) : List TileAt :=
  (stationPiece false b).map fun t => relabel "DRP" (moved (ox+32*(i:Int),y,0) t)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- The existing passTiles station flatMap with a generalized starting ordinal. -/
def sourceStations (bits : List Bool) (ox y : Int) (start : Nat) : List TileAt :=
  (bits.zipIdx start).flatMap fun bi => stationBlock ox y bi.2 bi.1

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- Initial continue-tail and its first reset fork, as used in routeRaw. -/
def tailBlock : List TileAt := resetPiece false .tail ++ [resetFork false true]

/-- One westward lower-reset iteration, including the fork32 columns west. -/
def lowerBlock (first : Bool) : List TileAt :=
  resetPiece false (if first then .lowerFirst else .lowerMiddle) ++
    resetPiece false .west ++ [moved (-32,0,0) (resetFork false false)]

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- The source lower-reset block placed at the j-th westward iteration. -/
def lowerAt (pick : Nat → Bool) (ox y : Int) (j : Nat) : List TileAt :=
  (lowerBlock (pick j)).map (moved (ox-1+32*(j:Int),y,0))

/-- Exactly the source descending-ordinal traversal, retaining symbolic n. -/
def lowerRun (pick : Nat → Bool) (ox y : Int) (n : Nat) : List TileAt :=
  (List.range n).reverse.flatMap fun k => lowerAt pick ox y (k+1)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- Source prefix before the final head path. -/
def routePrefix (ox y : Int) (n : Nat) : List TileAt :=
  tailBlock.map (moved (ox+32*(n:Int)-1,y,0)) ++
    lowerRun (fun j => decide (j=n)) ox y n

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.ProbeReader (paritySpell)

/-- The existing keyedRoute per-occurrence operation, exposed for its proof. -/
def keyedAt (p : Bool) (launch : String) (len i : Nat) (t : TileAt) : TileAt :=
  let keyed : TileAt := (t.1,fun e => (t.2 e).map (fun l => l ++ "#DRP.PFX"))
  let first := if i=0 then withFace keyed ym
    (some ("c43-r1-reset-start[" ++ paritySpell p ++ ",DRP.PFX]")) else keyed
  let last := if i+1=len then withFace first zp none else first
  let named := relabel "DRP" last
  if i+1=len then withFace named zp (some launch) else named

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end



end

-- source: Tile.Construction.FrameZero.Lo3Drop
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Lo3Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Spelling

abbrev query (s : State) : String :=
  labelSpell (.north (.lo true s 3))

def clean (s : State) (t : TileAt) : Prop :=
  t.2 zm ≠ some (query s)

def cleanList (s : State) (ts : List TileAt) : Prop :=
  ∀ t ∈ ts, clean s t

end Tile.Construction.FrameZero.Lo3Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling

def clean (query : String) (e : Direction 3) (t : TileAt) : Prop :=
  t.2 e ≠ some query

def cleanList (query : String) (e : Direction 3) (ts : List TileAt) : Prop :=
  ∀ t ∈ ts, clean query e t

end Tile.Construction.FrameZero.ReaderDrop



end


