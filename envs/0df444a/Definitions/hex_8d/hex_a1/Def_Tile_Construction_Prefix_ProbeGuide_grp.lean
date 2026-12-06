-- Prove2me | Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
-- name    : Tile_Construction_Prefix_ProbeGuide_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:21:25.486554+00:00
-- url     : https://prove2.me/theorems/8da1f932-4a4f-491a-b26e-d3cdf4f2cb47
-- title:
--   Prefix.ProbeGuide and 8 more modules
-- statement:
--   Definition layer of 9 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.ProbeReader`, `Tile.Construction.Prefix.Spelling`, `Tile.Construction.Prefix.Store`, `Tile.Construction.Prefix.ProbeStore`, `Tile.Construction.Prefix.NativeReturn`, `Tile.Construction.Prefix.ProbeNativeReturn`, `Tile.Construction.Prefix.Guide`, `Tile.Construction.Prefix.ProbeTailForkReplacementDesign`, `Tile.Construction.Prefix.ProbeGuide`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeReader.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Spelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Store.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeStore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/NativeReturn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeNativeReturn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Guide.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailForkReplacementDesign.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeGuide.lean

import Definitions.hex_c2.hex_05.Def_Tile_Construction_Prefix_PrefixStructuralReader
import Definitions.hex_f9.hex_67.Def_Tile_Construction_Race_Race55SourcePorts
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
import Init.Core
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
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.DeriveFintype

-- source: Tile.Construction.Prefix.ProbeReader
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

abbrev Parity := Bool

abbrev ReaderRole := Tile.Construction.Prefix.PrefixStructuralReader.Role

structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq

def transition (p : Parity) (s : State) (b : Bool) : Transition :=
  ⟨p, s, b, (step s b).1, (step s b).2⟩

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq

inductive GuidePort where
  | entrance
  | edge (i : Fin 62)
  | fork
  deriving DecidableEq

inductive ResetKey where
  | continueKey | terminalKey
  | dormant (s : State)
  deriving DecidableEq

inductive NorthPort where
  | lo (p : Parity) (s : State) (level : Nat)
  | ln (p : Parity) (s : State) (edge : Fin 2)
  | bi (p : Parity) (s : State)
  | cp (p : Parity) (s : State)
  | branch (p : Parity) (s : State) (bit : Bool)
  | q (p : Parity) (s : State) (bit : Bool)
  | d (p : Parity) (s : State) (bit : Bool)
  | sa (p : Parity) (s : State) (bit : Bool)
  | store (tr : Transition) (edge : StoreEdge)
  | northPath (tr : Transition) (edge : Nat)
  | evenJog (tr : Transition) (edge : Fin 2)
  | evenDrop (tr : Transition) (edge : Fin 2)
  | oddRepair (tr : Transition) (edge : Nat)
  | returnPath (tr : Transition) (edge : Nat)
  | bridge (tr : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

inductive Label where
  | north (port : NorthPort)
  | guide (p : Parity) (next : State) (port : GuidePort)
  | resetStart (p : Parity) (key : ResetKey)
  deriving DecidableEq

def readerPos (b : Bool) (role : ReaderRole) : Position 3 :=
  Tile.Construction.Prefix.PrefixStructuralReader.readerPos b role

def rawTile (p : Parity) (s : State) (b : Bool) : ReaderRole → PhysicalTile 3 Label
  | .lu => fun e =>
      if e = zm then some (.north (.lo p s 3))
      else if e = xp then some (.north (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (.north (.ln p s 0))
      else if e = xp then some (.north (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (.north (.ln p s 1))
      else if e = zm then some (.north (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (.north (.bi p s))
      else if e = xp then some (.north (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (.north (.cp p s))
      else if e = ym then some (.north (.branch p s false))
      else if e = yp then some (.north (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.north (.branch p s b))
      else if e = xm then some (.north (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (.north (.q p s b))
      else if e = (if b then yp else ym) then some (.north (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.north (.d p s b))
      else if e = xm then some (.north (.sa p s b)) else none

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List ReaderRole).map
    fun role => (readerPos b role, rawTile p s b role)

def paritySpell (p : Parity) : String := if p then "o" else "e"

def bitSpell (b : Bool) : String := if b then "1" else "0"

def stateSpell (p : Parity) (s : State) : String :=
  paritySpell p ++ ":k" ++ sourceName s

def transitionSpell (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ stateSpell tr.parity tr.current ++ "," ++
    bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++ "," ++
    stateSpell tr.parity tr.next

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]"
  | .bi p s => northBase <| "bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .cp p s => northBase <| "cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionSpell tr ++ "," ++
        (match edge with
         | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc") ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def guidePortSpell (p : Parity) (s : State) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]"
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      sourceName s ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]"

def resetKeySpell : ResetKey → String
  | .continueKey => "continue"
  | .terminalKey => "terminal"
  | .dormant s => "dormant-" ++ sourceName s

def labelSpell : Label → String
  | .north port => northPortSpell port
  | .guide p s port => guidePortSpell p s port
  | .resetStart p key =>
      "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]"

def physicalSpell (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  fun e => (t e).map labelSpell

end Tile.Construction.Prefix.ProbeReader



end

-- source: Tile.Construction.Prefix.Spelling
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Spelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

def paritySpell (p : Parity) : String := if p then "o" else "e"

def bitSpell (b : Bool) : String := if b then "1" else "0"

def stateSpell (p : Parity) (s : State) : String :=
  paritySpell p ++ ":k" ++ sourceName s

def transitionSpell (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ stateSpell tr.parity tr.current ++ "," ++
    bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++ "," ++
    stateSpell tr.parity tr.next

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]"
  | .bi p s => northBase <| "bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .cp p s => northBase <| "cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionSpell tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def guidePortSpell (p : Parity) (s : State) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]"
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      sourceName s ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]"

def resetKeySpell : ResetKey → String
  | .complete => "Q6SER-complete"
  | .dormant s => "dormant-" ++ sourceName s

def labelSpell : Label → String
  | .north g => northPortSpell g
  | .downDown g => "z9-down[z9-down[" ++ labelSpell g ++ "]]"
  | .entryRoute => "c43-r1-Q6SER[entry-route]"
  | .guide p s port => guidePortSpell p s port
  | .resetStart p key => "c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      resetKeySpell key ++ "]"
  | .doubleIn p s b => "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++
      sourceName s ++ "," ++ bitSpell b ++ "]"
  | .doubleOut p s b => "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++
      sourceName s ++ "," ++ bitSpell b ++ "]"
  | .doubleEdge p s b i => "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++
      "," ++ sourceName s ++ "," ++ bitSpell b ++ "," ++ toString i.val ++ "]"
  | .markIn p s => "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]"
  | .markEdge p s i => "c43-r1-edge[Q6SEAL,mark," ++
      guidePortSpell p s .entrance ++ "," ++ toString i ++ "]"
  | .backwriteIn => "c43-r1-Q6SER[backwrite,o,in]"
  | .backwriteEdge i => "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]"
  | .backwriteResume => "c43-r1-Q6SER[backwrite,o,resume]"

def physicalSpell (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  fun e => (t e).map labelSpell

end Tile.Construction.Prefix.Spelling



end

-- source: Tile.Construction.Prefix.Store
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Store

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

def sourceStartY (b : Bool) : Int := if b then 3 else -1

def sourceStoreY (w : Bool) : Int := if w then 16 else 18

def storeX (p : Parity) : Int := if p then -1 else 0

def northRunCount (b w : Bool) : Nat :=
  if b then (if w then 12 else 14) else (if w then 16 else 18)

def tile2 (d₁ : Direction 3) (g₁ : Label)
    (d₂ : Direction 3) (g₂ : Label) : PhysicalTile 3 Label := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def startTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  if p then
    tile2 xp (.north (.sa p s b)) xm (.north (.store tr .saSa2))
  else
    tile2 xp (.north (.sa p s b)) zp (.north (.store tr .saSb))

def startSecondTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 xp (.north (.store tr .saSa2)) zp (.north (.store tr .saSb))

def bridgeStartTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 zm (.north (.store tr .saSb)) zp (.north (.store tr .sbSc))

def northCornerTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 zm (.north (.store tr .sbSc)) yp (.north (.northPath tr 0))

def northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 ym (.north (.northPath tr i.val)) yp (.north (.northPath tr (i.val + 1)))

def evenTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let k := northRunCount b (step s b).1
  [(pos 0 y 2, tile2 ym (.north (.northPath tr k)) xp (.north (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (.north (.evenJog tr 0)) xp (.north (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (.north (.evenJog tr 1)) zm (.north (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))]

def oddTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let k := northRunCount b (step s b).1
  [(pos (-1) y 2, tile2 ym (.north (.northPath tr k)) zm (.north (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (.north (.oddRepair tr 0)) xp (.north (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (.north (.oddRepair tr 1)) xp (.north (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (.north (.oddRepair tr 3)) zm (.north (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))]

def rawStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile p s b)] ++
    (if p then [(pos (-1) ys 0, startSecondTile p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile p s b),
     (pos x ys 2, northCornerTile p s b)]
  let run := (List.finRange (northRunCount b (step s b).1)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile p s b i)
  start ++ run ++ if p then oddTerminal p s b else evenTerminal p s b

end Tile.Construction.Prefix.Store



end

-- source: Tile.Construction.Prefix.ProbeStore
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

def sourceStartY (b : Bool) : Int := if b then 3 else -1

def sourceStoreY (w : Bool) : Int := if w then 16 else 18

def storeX (p : Parity) : Int := if p then -1 else 0

def northRunCount (b w : Bool) : Nat :=
  if b then (if w then 12 else 14) else (if w then 16 else 18)

def tile2 (d₁ : Direction 3) (g₁ : Label)
    (d₂ : Direction 3) (g₂ : Label) : PhysicalTile 3 Label := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def startTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  if p then
    tile2 xp (.north (.sa p s b)) xm (.north (.store tr .saSa2))
  else
    tile2 xp (.north (.sa p s b)) zp (.north (.store tr .saSb))

def startSecondTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 xp (.north (.store tr .saSa2)) zp (.north (.store tr .saSb))

def bridgeStartTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 zm (.north (.store tr .saSb)) zp (.north (.store tr .sbSc))

def northCornerTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 zm (.north (.store tr .sbSc)) yp (.north (.northPath tr 0))

def northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 ym (.north (.northPath tr i.val)) yp (.north (.northPath tr (i.val + 1)))

def evenTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let k := northRunCount b (step s b).1
  [(pos 0 y 2, tile2 ym (.north (.northPath tr k)) xp (.north (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (.north (.evenJog tr 0)) xp (.north (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (.north (.evenJog tr 1)) zm (.north (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))]

def oddTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let k := northRunCount b (step s b).1
  [(pos (-1) y 2, tile2 ym (.north (.northPath tr k)) zm (.north (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (.north (.oddRepair tr 0)) xp (.north (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (.north (.oddRepair tr 1)) xp (.north (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (.north (.oddRepair tr 3)) zm (.north (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))]

def rawStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile p s b)] ++
    (if p then [(pos (-1) ys 0, startSecondTile p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile p s b),
     (pos x ys 2, northCornerTile p s b)]
  let run := (List.finRange (northRunCount b (step s b).1)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile p s b i)
  start ++ run ++ if p then oddTerminal p s b else evenTerminal p s b

end Tile.Construction.Prefix.ProbeStore



end

-- source: Tile.Construction.Prefix.NativeReturn
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

abbrev Pt := Int × Int × Int

def toward (a b : Pt) : Direction 3 :=
  if b.1 = a.1 + 1 then xp else
  if b.1 = a.1 - 1 then xm else
  if b.2.1 = a.2.1 + 1 then yp else
  if b.2.1 = a.2.1 - 1 then ym else
  if b.2.2 = a.2.2 + 1 then zp else zm

def evenReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  let rise := if w then [(3,y,0), (3,17,0), (3,18,0)] else [(3,y,0)]
  rise ++
    [(3,18,1), (3,18,2), (3,18,3)] ++
    (List.range 17).map (fun k => (3, 17 - (k : Int), 3)) ++
    [(3,1,2), (3,1,1), (3,1,0), (4,1,0)]

def oddReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  [(3,y,0), (4,y,0), (4,y,1), (4,y,2), (4,y,3)] ++
    (List.range (19 - y).toNat).map (fun k => (4, y + 1 + (k : Int), 3)) ++
    [(5,19,3)] ++
    (List.range 18).map (fun k => (5, 18 - (k : Int), 3)) ++
    [(5,1,2), (5,1,1), (5,1,0), (6,1,0)]

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  if p then oddReturnPoints w else evenReturnPoints w

def returnPoint (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  (returnPoints p w)[i.val]'i.isLt

def predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if i.val = 0 then (2, sourceStoreY w, 0)
  else returnPoint p w ⟨i.val - 1, by omega⟩

def successor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if h : i.val + 1 < (returnPoints p w).length then
    returnPoint p w ⟨i.val + 1, h⟩
  else if p then (7,1,0) else (5,1,0)

def returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : PhysicalTile 3 Label :=
  let w := (step s b).1
  let tr := transition p s b
  let q := (step s b).2
  fun e =>
    if e = toward (returnPoint p w i) (predecessor p w i) then
      some (.north (.returnPath tr i.val))
    else if e = toward (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        .north (.returnPath tr (i.val + 1)) else .north (.lo p q 0))
    else none

def evenLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := (step s b).2
  [(pos 5 1 0, tile2 xm (.north (.lo p q 0)) xp (.north (.lo p q 1))),
   (pos 6 1 0, tile2 xm (.north (.lo p q 1)) xp (.north (.lo p q 2))),
   (pos 7 1 0, tile2 xm (.north (.lo p q 2)) zp (.north (.lo p q 3)))]

def oddLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := (step s b).2
  [(pos 7 1 0, tile2 xm (.north (.lo p q 0)) zp (.north (.lo p q 3)))]

end Tile.Construction.Prefix.NativeReturn



end

-- source: Tile.Construction.Prefix.ProbeNativeReturn
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

abbrev Pt := Int × Int × Int

def toward (a b : Pt) : Direction 3 :=
  if b.1 = a.1 + 1 then xp else
  if b.1 = a.1 - 1 then xm else
  if b.2.1 = a.2.1 + 1 then yp else
  if b.2.1 = a.2.1 - 1 then ym else
  if b.2.2 = a.2.2 + 1 then zp else zm

def evenReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  let rise := if w then [(3,y,0), (3,17,0), (3,18,0)] else [(3,y,0)]
  rise ++
    [(3,18,1), (3,18,2), (3,18,3)] ++
    (List.range 17).map (fun k => (3, 17 - (k : Int), 3)) ++
    [(3,1,2), (3,1,1), (3,1,0), (4,1,0)]

def oddReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  [(3,y,0), (4,y,0), (4,y,1), (4,y,2), (4,y,3)] ++
    (List.range (19 - y).toNat).map (fun k => (4, y + 1 + (k : Int), 3)) ++
    [(5,19,3)] ++
    (List.range 18).map (fun k => (5, 18 - (k : Int), 3)) ++
    [(5,1,2), (5,1,1), (5,1,0), (6,1,0)]

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  if p then oddReturnPoints w else evenReturnPoints w

def returnPoint (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  (returnPoints p w)[i.val]'i.isLt

def predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if i.val = 0 then (2, sourceStoreY w, 0)
  else returnPoint p w ⟨i.val - 1, by omega⟩

def successor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if h : i.val + 1 < (returnPoints p w).length then
    returnPoint p w ⟨i.val + 1, h⟩
  else if p then (7,1,0) else (5,1,0)

def returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : PhysicalTile 3 Label :=
  let w := (step s b).1
  let tr := transition p s b
  let q := (step s b).2
  fun e =>
    if e = toward (returnPoint p w i) (predecessor p w i) then
      some (.north (.returnPath tr i.val))
    else if e = toward (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        .north (.returnPath tr (i.val + 1)) else .north (.lo p q 0))
    else none

def evenLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := (step s b).2
  [(pos 5 1 0, tile2 xm (.north (.lo p q 0)) xp (.north (.lo p q 1))),
   (pos 6 1 0, tile2 xm (.north (.lo p q 1)) xp (.north (.lo p q 2))),
   (pos 7 1 0, tile2 xm (.north (.lo p q 2)) zp (.north (.lo p q 3)))]

def oddLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := (step s b).2
  [(pos 7 1 0, tile2 xm (.north (.lo p q 0)) zp (.north (.lo p q 3)))]

end Tile.Construction.Prefix.ProbeNativeReturn



end

-- source: Tile.Construction.Prefix.Guide
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Guide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

def polyline : List Pt → List Pt
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: axisSegment a b ++ (polyline (b :: rest)).drop 1

def guidePoints : List Pt := polyline
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

theorem guide_length : guidePoints.length = 65 := by decide

def sourcePoint (i : Fin 65) : Pt :=
  guidePoints[i.val]'(by simpa [guide_length] using i.isLt)

def prevPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val, by omega⟩

def thisPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 1, by omega⟩

def nextPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 2, by omega⟩

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (p : Parity) (next : State) (i : Fin 63) : PhysicalTile 3 Label := fun e =>
  if e = toward (thisPoint i) (prevPoint i) then some (.guide p next (incoming i))
  else if e = toward (thisPoint i) (nextPoint i) then some (.guide p next (outgoing i))
  else none

def guidePiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile p next i)

end Tile.Construction.Prefix.Guide



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Source-role spelling, deliberately without a global change to fPN. -/
def sourceFork (p : Bool) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Race.Race55Source.baseSpell
      (Tile.Construction.Race.Race55Source.nativeTile (.fork p))

/-- The existing side-zero repaired fork in physical frame j. -/
def oldFork (j : Fin 4) (p : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
      (sourceFork p))

def outputDir (j : Fin 4) : Direction 3 :=
  Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp

/-- Already a PHYSICAL label: do not frame it again with j. -/
def seamLabel (s : Fin 4) (p : Bool) : String :=
  Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
      (s, .resetTerminal p))

/-- Replace precisely the physical outward face; retain all five other faces.
The installed specialization must use j = opp s, not j = s. -/
def newFork (j s : Fin 4) (p : Bool) : PhysicalTile 3 String :=
  fun d => if d = outputDir j then some (seamLabel s p) else oldFork j p d

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Prefix.ProbeGuide
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward)

def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

def polyline : List Pt → List Pt
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: axisSegment a b ++ (polyline (b :: rest)).drop 1

def guidePoints : List Pt := polyline
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

theorem guide_length : guidePoints.length = 65 := by decide

def sourcePoint (i : Fin 65) : Pt :=
  guidePoints[i.val]'(by simpa [guide_length] using i.isLt)

def prevPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val, by omega⟩

def thisPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 1, by omega⟩

def nextPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 2, by omega⟩

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (p : Parity) (next : State) (i : Fin 63) : PhysicalTile 3 Label := fun e =>
  if e = toward (thisPoint i) (prevPoint i) then some (.guide p next (incoming i))
  else if e = toward (thisPoint i) (nextPoint i) then some (.guide p next (outgoing i))
  else none

def guidePiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile p next i)

end Tile.Construction.Prefix.ProbeGuide



end


