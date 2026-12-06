-- Prove2me | Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
-- name    : Tile_Construction_Prefix_Decrement_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:33:47.066994+00:00
-- url     : https://prove2.me/theorems/eda1e8d3-3079-49c6-a3cb-47b72471bb3e
-- title:
--   Prefix.Decrement and 7 more modules
-- statement:
--   Definition layer of 8 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.ProbeStation`, `Tile.Construction.Prefix.ProbeResetLN`, `Tile.Construction.Prefix.WorkingReset`, `Tile.Construction.Prefix.Station`, `Tile.Construction.Prefix.ProbeFamily`, `Tile.Construction.Prefix.EvenStation`, `Tile.Construction.Prefix.OddFamily`, `Tile.Construction.Prefix.Decrement`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeStation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeResetLN.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/WorkingReset.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Station.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/OddFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Decrement.lean

import Definitions.hex_8f.hex_03.Def_Tile_Construction_Prefix_Tail
import Definitions.hex_ed.hex_e8.Def_Tile_Construction_Prefix_Stitch
import Definitions.hex_57.hex_97.Def_Tile_Construction_Prefix_StationShift
import Definitions.hex_c6.hex_7c.Def_Tile_Construction_Prefix_Backwrite
import Definitions.hex_24.hex_44.Def_Tile_Construction_Prefix_ProbeStationShift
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Init.Core
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs

-- source: Tile.Construction.Prefix.ProbeStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeGuide

open Tile.Construction.Prefix.ProbeStationShift

/-- `private_native` removes the old LO3 launch and joins the guide. -/
def nativeLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if q = pos 7 1 0 && e = zp then none
    else if q = pos 7 1 0 && e = xp then some (.guide p next .entrance)
    else t e

def nativePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  readerPiece p s b ++ shiftedStorePiece p s b ++
    shiftedReturnPiece p s b ++
    (shiftedLoTail p s b).map fun (q,t) => (q, nativeLoTile p s b q t)

def resetKey : State → ResetKey
  | .done false => .continueKey
  | .done true => .terminalKey
  | s => .dormant s

def forkTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if e = xm then some (.guide p next .fork)
    else if e = zp then some (.north (.lo p next 3))
    else if e = yp then some (.resetStart p (resetKey next))
    else none

def stationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  nativePiece p s b ++ guidePiece p (step s b).2 ++
    [(pos 31 1 0, forkTile p s b)]

end Tile.Construction.Prefix.ProbeStation



end

-- source: Tile.Construction.Prefix.ProbeResetLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeResetLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

set_option backward.isDefEq.respectTransparency false in
inductive Phase where
  | tail | lowerFirst | lowerMiddle | west | head | bridge
  deriving DecidableEq, Fintype

/-- Original restart geometry, including the full Probe head and terminal bridge. -/
def points : Phase → List Pt
  | .tail => Tile.Construction.Prefix.Stitch.points .tail
  | .lowerFirst => Tile.Construction.Prefix.Stitch.points .lowerFirst
  | .lowerMiddle => Tile.Construction.Prefix.Stitch.points .lowerMiddle
  | .west => Tile.Construction.Prefix.Stitch.points .west
  | .head => polyline Tile.Construction.Prefix.Stitch.headCorners
  | .bridge => [(0,2,0),(0,3,0),(0,4,0)]

inductive Port where
  | edge (p : Bool) (phase : Phase) (i : Nat)
  | continueIn (p : Bool) | terminalIn (p : Bool)
  | tailFork (p : Bool) | lower (p : Bool) (first : Bool)
  | westIn (p : Bool) | arrive (p : Bool) | upper (p : Bool)
  | launch (p : Bool) | r2
  deriving DecidableEq

def phaseStem (p : Bool) : Phase → String
  | .tail => "tail," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p
  | .lowerFirst => "lower," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",first"
  | .lowerMiddle => "lower," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",middle"
  | .west => "west," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p
  | .head => "head," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p
  | .bridge => "bridge," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p

/-- Original rlab spellings, with the head's actual opposite-parity Probe launch. -/
def spell : Port → String
  | .edge p ph i => "c43-r1-edge[" ++ phaseStem p ph ++ "," ++ toString i ++ "]"
  | .continueIn p => "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
                      ",continue]"
  | .terminalIn p => "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
                      ",terminal]"
  | .tailFork p => "c43-r1-reset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell
                      p ++ "]"
  | .lower p first => "c43-r1-reset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
      (if first then ",first]" else ",middle]")
  | .westIn p => "c43-r1-reset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
                  "]"
  | .arrive p => "c43-r1-reset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]"
  | .upper p => "c43-r1-reset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]"
  | .launch p => Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo (!p) .head 3))
  | .r2 => "c43-r1-r2-port[]"

def producer : Phase → Pt
  | .tail | .bridge => (0,1,0)
  | .lowerFirst | .lowerMiddle | .head => (0,8,5)
  | .west => (-1,8,5)

def firstPort (p : Bool) : Phase → Port
  | .tail => .continueIn p | .bridge => .terminalIn p
  | .lowerFirst => .lower p true | .lowerMiddle => .lower p false
  | .west => .westIn p | .head => .upper p

def finalPort (p : Bool) : Phase → Port
  | .tail => .tailFork p
  | .lowerFirst | .lowerMiddle => .westIn p
  | .west => .arrive p | .head => .launch p | .bridge => .r2

def finalDirection : Phase → Direction 3
  | .head => zp | .bridge => yp | _ => xm

/-- Serial source roles preserve outgoing/final overwrite priority. The continue
patch is exactly the first tail tile's ym input, represented by firstPort. -/
def serialTile (p : Bool) (ph : Phase) (i : Fin (points ph).length) : PhysicalTile 3 Port :=
  let here := (points ph)[i.val]
  let prev := if h : i.val = 0 then producer ph else (points ph)[i.val-1]'(by omega)
  let input := if i.val = 0 then firstPort p ph else .edge p ph (i.val-1)
  fun e =>
    if h : i.val+1 < (points ph).length then
      if e = toward here ((points ph)[i.val+1]'h) then some (.edge p ph i.val)
      else if e = toward here prev then some input else none
    else if e = finalDirection ph then some (finalPort p ph)
    else if e = toward here prev then some input else none

/-- Both actual reset forks, distinguished by first/middle incoming and lower ports. -/
def forkTile (p first : Bool) : PhysicalTile 3 Port := fun e =>
  if e = xp then some (if first then .tailFork p else .arrive p)
  else if e = zm then some (.lower p first)
  else if e = zp then some (.upper p) else none

inductive Role where
  | serial (p : Bool) (ph : Phase) (i : Fin (points ph).length)
  | fork (p first : Bool)
  | guard
  deriving DecidableEq, Fintype

opaque roleFintype : Fintype Role := inferInstance

def typedFaces : Role → PhysicalTile 3 Port
  | .serial p ph i => serialTile p ph i
  | .fork p first => forkTile p first
  | .guard => fun _ => none

def faces (r : Role) : PhysicalTile 3 String := fun e => (typedFaces r e).map spell

def recipe : Tile.Construction.Prefix.Index.Recipe String where
  RawIndex := Role
  finite := roleFintype
  faces := faces

def family : Tile.Construction.Family.Family String := recipe.family

end Tile.Construction.Prefix.ProbeResetLN



end

-- source: Tile.Construction.Prefix.WorkingReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.WorkingReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Prefix.Stitch (ResetPhase points producer finalDirection)

def resetEntry : String := "c43-r1-reset-start[o,Q6SER-complete]"

def returnEntry : String := "c43-r1-Q6SER-direct-return[from-head]"

def returnExit : String := "c43-r1-Q6SER-direct-return[to-q0]"

def namespaceReset (l : String) : String := "c43-r1-Q6SER-working-reset[" ++ l ++ "]"

def edgeStem : ResetPhase → String
  | .tail => "tail,o"
  | .lowerFirst => "lower,o,first"
  | .lowerMiddle => "lower,o,middle"
  | .west => "west,o"
  | .head => "head,o"

def edge (p : ResetPhase) (k : Nat) : String :=
  namespaceReset ("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]")

def firstLabel : ResetPhase → String
  | .tail => resetEntry
  | .lowerFirst => namespaceReset "c43-r1-reset-lower[o,first]"
  | .lowerMiddle => namespaceReset "c43-r1-reset-lower[o,middle]"
  | .west => namespaceReset "c43-r1-reset-west-in[o]"
  | .head => namespaceReset "c43-r1-reset-upper[o]"

def finalLabel : ResetPhase → String
  | .tail => namespaceReset "c43-r1-reset-tail-fork[o]"
  | .lowerFirst | .lowerMiddle => namespaceReset "c43-r1-reset-west-in[o]"
  | .west => namespaceReset "c43-r1-reset-arrive[o]"
  | .head => returnEntry

def producer : ResetPhase → Pt
  | .tail => (0,1,0)
  | .lowerFirst | .lowerMiddle | .head => (0,8,5)
  | .west => (-1,8,5)

def finalDirection : ResetPhase → Direction 3
  | .tail | .lowerFirst | .lowerMiddle | .west => xm
  | .head => zm

/-- Source serial-path tile; internal labels record the source edge phase.
The last head tile uses the newly exposed downward return seam. -/
def resetTile (p : ResetPhase) (i : Fin (points p).length) : PhysicalTile 3 String :=
  let q := (points p)[i.val]
  let prev := if h : i.val = 0 then producer p
    else (points p)[i.val - 1]'(by omega)
  let il := if i.val = 0 then firstLabel p else edge p (i.val - 1)
  fun d =>
    if d = toward q prev then some il
    else if h : i.val + 1 < (points p).length then
      if d = toward q ((points p)[i.val + 1]'h) then some (edge p i.val) else none
    else if d = finalDirection p then some (finalLabel p) else none

/-- The two source reset forks share their upper port, with distinct
first/middle downward phases and distinct east incoming ports. -/
def resetFork (first : Bool) : PhysicalTile 3 String := fun d =>
  if d = xp then some (namespaceReset (if first then
    "c43-r1-reset-tail-fork[o]" else "c43-r1-reset-arrive[o]"))
  else if d = zm then some (firstLabel (if first then .lowerFirst else .lowerMiddle))
  else if d = zp then some (firstLabel .head) else none

abbrev ResetRole := (Sigma fun p : ResetPhase => Fin (points p).length) ⊕ Bool

def faces : ResetRole → PhysicalTile 3 String
  | .inl ⟨p,i⟩ => resetTile p i
  | .inr first => resetFork first

def recipe : Recipe String where
  RawIndex := ResetRole
  faces := faces

def family : Tile.Construction.Family.Family String := recipe.family

/-- This is the physical head awaited by the final odd Q6 station. -/
def headTile : PhysicalTile 3 String := resetTile .tail ⟨0, by decide⟩

end Tile.Construction.Prefix.WorkingReset



end

-- source: Tile.Construction.Prefix.Station
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Backwrite

/-- `raw_station` applies `downlabel` twice to all native faces at tail
stations. The reader's LU input exception is already in `readerTile`. -/
def wrapNative (s : State) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  if hasTail s then fun e => (t e).map .downDown else t

def storeSite (s : State) (b : Bool) : Position 3 :=
  pos 2 (sourceStoreY (step s b).1 + 1) 0

def returnSite (s : State) (b : Bool) : Position 3 :=
  pos 3 (sourceStoreY (step s b).1 + 1) 0

def nativeStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let original := wrapNative s t
  fun e =>
    if hasTail s && q = storeSite s b && e = xp then none
    else if hasTail s && q = storeSite s b && e = zm then
      some (.doubleIn p s b)
    else original e

def nativeReturnTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let original := wrapNative s t
  fun e =>
    if hasTail s && q = returnSite s b && e = xm then none
    else if hasTail s && q = returnSite s b && e = zm then
      some (.doubleOut p s b)
    else original e

/-- `private_native` removes LO3's old upward port and gives it the guide
entrance. The tail marker and unique trigger each divert that entrance to
their private downward route. -/
def nativeLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let next := (step s b).2
  let original := wrapNative s t
  fun e =>
    if q = pos 7 1 0 && e = zp then none
    else if q = pos 7 1 0 && e = xp then
      if hasTail s || isTrigger s b then none
      else some (.guide p next .entrance)
    else if q = pos 7 1 0 && e = zm then
      if hasTail s then some (.markIn p next)
      else if isTrigger s b then some .backwriteIn
      else original e
    else original e

def nativePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  readerPiece p s b ++
    (shiftedStorePiece p s b).map (fun (q,t) => (q, nativeStoreTile p s b q t)) ++
    (if hasTail s then doublePiece p s b else []) ++
    (shiftedReturnPiece p s b).map (fun (q,t) => (q, nativeReturnTile p s b q t)) ++
    (shiftedLoTail p s b).map (fun (q,t) => (q, nativeLoTile p s b q t))

def firstGuideTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if q = pos 8 1 0 && e = xm && (hasTail s || isTrigger s b) then none
    else if q = pos 8 1 0 && e = zm then
      if hasTail s then some (.guide p next .entrance)
      else if isTrigger s b then some .backwriteResume
      else t e
    else t e

def patchedGuidePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (guidePiece p (step s b).2).map fun (q,t) => (q, firstGuideTile p s b q t)

def resetKey (s : State) : ResetKey :=
  if s = .done then .complete else .dormant s

def forkTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if e = xm then some (.guide p next .fork)
    else if e = zp then some (.north (.lo p next 3))
    else if e = yp then some (.resetStart p (resetKey next))
    else none

/-- The odd source bit-station order at `p = true`, including the one
BACKWRITE route when `isTrigger s b` holds. The even source repair, physical
six-face equality, and joint receiver proof remain separate. -/
def stationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  nativePiece p s b ++
    (if hasTail s then markerPiece p (step s b).2 else []) ++
    (if isTrigger s b then backwritePiece else []) ++
    patchedGuidePiece p s b ++
    [(pos 31 1 0, forkTile p s b)]

end Tile.Construction.Prefix.Station



end

-- source: Tile.Construction.Prefix.ProbeFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

abbrev StationParam := Parity × State × Bool

abbrev StationIndex :=
  Sigma fun sb : StationParam => Fin (stationPiece sb.1 sb.2.1 sb.2.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Label :=
  ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Tile.Construction.Family.Family Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

/-- Common String labels are applied to the same semantic station indices. -/
def stringFamily : Tile.Construction.Family.Family String := stationFamily.map physicalSpell

end Tile.Construction.Prefix.ProbeFamily



end

-- source: Tile.Construction.Prefix.EvenStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

def backwriteIn : String := "c43-r1-Q6SER[backwrite,e,in]"

def backwriteResume : String := "c43-r1-Q6SER[backwrite,e,resume]"

def backwriteEdge (i : Nat) : String := "c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]"

/-- Only the trigger's two private ports differ at this label boundary. -/
def evenSpell : Label → String
  | .backwriteIn => backwriteIn
  | .backwriteResume => backwriteResume
  | l => labelSpell l

def spellTile (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  fun d => (t d).map evenSpell

def doublePoints (y : Int) : List Pt :=
  ((List.range 14).map fun k => (2,y,-((k + 1 : Nat) : Int))) ++
  ((List.range 14).map fun k => (3,y,-((14 - k : Nat) : Int)))

theorem double_length (y : Int) : (doublePoints y).length = 28 := by
  simp [doublePoints]

def doublePoint (y : Int) (i : Fin 28) : Pt :=
  (doublePoints y)[i.val]'(by simpa [double_length] using i.isLt)

def doubleTile (s : State) (b : Bool) (i : Fin 28) : PhysicalTile 3 Label :=
  let y := sourceStoreY (step s b).1 + 1
  let q := doublePoint y i
  let prev := if i.val = 0 then (2,y,0) else doublePoint y ⟨i.val - 1, by omega⟩
  let next := if h : i.val + 1 < 28 then doublePoint y ⟨i.val + 1,h⟩ else (3,y,0)
  fun d =>
    if d = toward q prev then
      some (if i.val = 0 then .doubleIn false s b else .doubleEdge false s b ⟨i.val - 1, by omega⟩)
    else if d = toward q next then
      some (if i.val + 1 < 28 then .doubleEdge false s b ⟨i.val, by omega⟩
                                      else .doubleOut false s b)
    else none

def doublePiece (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1 + 1
  (List.finRange 28).map fun i =>
    let q := doublePoint y i
    (pos q.1 q.2.1 q.2.2, doubleTile s b i)

/-- The direct even source undoes the entry-route patch on the initial LU. -/
def reader (s : State) (b : Bool) (r : Tile.Construction.Prefix.PrefixStructuralReader.Role) :
    PhysicalTile 3 Label :=
  if s = .head ∧ r = .lu then rawTile false s b r else readerTile false s b r

def native (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  (([.lu,.ln,.pb,.bl,.en,.branch,.branchBack,.branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
    fun r => (readerPos b r, reader s b r)) ++
  (shiftedStorePiece false s b).map (fun (q,t) => (q,nativeStoreTile false s b q t)) ++
  (if hasTail s then doublePiece s b else []) ++
  (shiftedReturnPiece false s b).map (fun (q,t) => (q,nativeReturnTile false s b q t)) ++
  (shiftedLoTail false s b).map (fun (q,t) => (q,nativeLoTile false s b q t))

def corners : List Pt :=
  [(7,1,0),
   (7,1,-15),
   (-98,1,-15),
   (-98,18,-15),
   (-96,18,-15),
   (-96,17,-15),
   (-94,17,-15),
   (-94,17,-14),
   (-64,17,-14),
   (-64,19,-14),
   (-62,19,-14),
   (-62,19,-15),
   (-35,19,-15),
   (-35,17,-15),
   (-32,17,-15),
   (-32,19,-15),
   (-30,19,-15),
   (-30,19,-14),
   (-29,19,-14),
   (-29,19,-15),
   (-3,19,-15),
   (-3,17,-15),
   (0,17,-15),
   (0,19,-15),
   (2,19,-15),
   (2,19,-14),
   (0,19,-14),
   (0,19,-13),
   (-65,19,-13),
   (-65,20,-13),
   (-64,20,-13),
   (-64,20,-15),
   (-64,19,-15),
   (-63,19,-15),
   (-63,20,-15),
   (-33,20,-15),
   (-33,20,-14),
   (-32,20,-14),
   (-32,19,-14),
   (-31,19,-14),
   (-31,20,-14),
   (-31,20,-15),
   (-1,20,-15),
   (-1,20,-14),
   (-3,20,-14),
   (-3,19,-14),
   (-5,19,-14),
   (-5,25,-14),
   (-33,25,-14),
   (-33,26,-14),
   (-35,26,-14),
   (-35,25,-14),
   (-65,25,-14),
   (-65,26,-14),
   (-67,26,-14),
   (-67,25,-14),
   (-96,25,-14),
   (-96,25,-11),
   (-97,25,-11),
   (-97,25,-10),
   (-97,2,-10),
   (8,2,-10),
   (8,1,-10),
   (8,1,-1)]

/-- Expand the pinned path by its 63 geometric runs. -/
def detour : List Pt := (polyline corners).drop 1

def detourTile (i : Fin detour.length) : PhysicalTile 3 String :=
  let q := detour[i.val]
  let prev := if i.val = 0 then (7,1,0) else detour[i.val - 1]'(by omega)
  let input := if i.val = 0 then backwriteIn else backwriteEdge (i.val - 1)
  fun d =>
    if d = toward q prev then some input
    else if h : i.val + 1 < detour.length then
      if d = toward q (detour[i.val + 1]'h) then some (backwriteEdge i.val) else none
    else if d = zp then some backwriteResume else none

def detourPiece : List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange detour.length).map fun i =>
    let q := detour[i.val]
    (pos q.1 q.2.1 q.2.2, detourTile i)

/-- Actual even station order from `q_station`, including its native
initial LU and the repaired even BACKWRITE. -/
def stationPiece (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 String) :=
  ((native s b ++ (if hasTail s then markerPiece false (step s b).2 else [])).map
    fun (q,t) => (q,spellTile t)) ++
  (if isTrigger s b then detourPiece else []) ++
  ((patchedGuidePiece false s b ++ [(pos 31 1 0, forkTile false s b)]).map
    fun (q,t) => (q,spellTile t))

abbrev StationIndex := Sigma fun sb : State × Bool => Fin (stationPiece sb.1 sb.2).length

opaque stationIndexFintype : Fintype StationIndex := inferInstance

/-- Source-role family of even bit stations. It is one component of Q6E,
not the full Q6E inventory or the stitched even joint stock. -/
def recipe : Tile.Construction.Prefix.Index.Recipe String where
  RawIndex := StationIndex
  finite := stationIndexFintype
  faces := fun i => ((stationPiece i.1.1 i.1.2)[i.2.val]'i.2.isLt).2

def family : Tile.Construction.Family.Family String := recipe.family

end Tile.Construction.Prefix.EvenStation



end

-- source: Tile.Construction.Prefix.OddFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

abbrev StationParam := State × Bool

abbrev StationIndex :=
  Sigma fun sb : StationParam => Fin (stationPiece true sb.1 sb.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Label :=
  ((stationPiece true i.1.1 i.1.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Tile.Construction.Family.Family Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3), (q, t) ∈ stationPiece true s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece true s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨s, b, ((stationPiece true s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece true s b)[i.val]'i.isLt ∈ stationPiece true s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece true s b)[i.val]'i.isLt =
        (((stationPiece true s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece true s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

/-- Common String labels are applied to the same semantic station indices. -/
def stringFamily : Tile.Construction.Family.Family String := stationFamily.map physicalSpell

end Tile.Construction.Prefix.OddFamily



end

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- Even and odd HEAD landing roles, in the installed two-key order. -/
def parity (i : Fin 2) : Bool := if i.val = 0 then false else true

/-- Both roles are actual reader constructors; the bit does not affect LU. -/
def reader (p : Bool) (b : Bool) : PhysicalTile 3 Label :=
  if p then readerTile true .head b .lu
  else Tile.Construction.Prefix.EvenStation.reader .head b .lu

/-- Source-spelled semantic landing family, indexed by the two parity roles. -/
def family : Tile.Construction.Family.Family String where
  Index := Fin 2
  gen i := physicalSpell (reader (parity i) false)

/-- The independent HEAD landing port grammar. -/
def allows (e : Direction 3) (l : String) : Prop :=
  ∃ p : Bool,
    (e = xp ∧ l = labelSpell (.north (.ln p .head 0))) ∨
    (e = zm ∧ l = labelSpell (.north (.lo p .head 3)))

end Tile.Construction.Prefix.Decrement



end


