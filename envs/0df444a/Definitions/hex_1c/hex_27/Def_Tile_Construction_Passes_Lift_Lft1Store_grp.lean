-- Prove2me | Definitions.hex_1c.hex_27.Def_Tile_Construction_Passes_Lift_Lft1Store_grp
-- name    : Tile_Construction_Passes_Lift_Lft1Store_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:40:43.806398+00:00
-- url     : https://prove2.me/theorems/1c276a11-cea6-44ea-a61c-d364ee7dc252
-- title:
--   Passes.Lift.Lft1Store and 11 more modules
-- statement:
--   Definition layer of 12 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Tdn.Core`, `Tile.Construction.Passes.Tdm.Core`, `Tile.Construction.Passes.Delay.SpellingFields`, `Tile.Construction.Passes.Delay.StateView`, `Tile.Construction.Passes.Lift.Lft1Spelling`, `Tile.Construction.Passes.Lift.Lft1Reader`, `Tile.Construction.Passes.Delay.West`, `Tile.Construction.Passes.Fan.Core`, `Tile.Construction.Passes.Delay.Core`, `Tile.Construction.Passes.Fan.Spelling`, `Tile.Construction.Passes.Delay.Store`, `Tile.Construction.Passes.Lift.Lft1Store`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/Core.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/Core.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/SpellingFields.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StateView.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Spelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Reader.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/West.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Core.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Core.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Spelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Store.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Store.lean

import Definitions.hex_06.hex_0a.Def_Tile_Construction_Passes_Delay_Control
import Definitions.hex_e4.hex_79.Def_Tile_Construction_Passes_Lift_Lft1Control
import Definitions.hex_09.hex_d8.Def_Tile_Construction_Family_SeedFrozenRoots_grp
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Std.Data.String.ToNat

-- source: Tile.Construction.Passes.Tdn.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Core

abbrev Pass := Fin 12

abbrev Parity := Bool

def parityName (p : Parity) : String := if p then "o" else "e"

def passName (j : Pass) : String :=
  "TDN." ++ toString (j.val + 1)

/-- The source keyed-route name.  Pass twelve deliberately changes family. -/
def keyName (j : Pass) : String :=
  if j.val < 11 then "TDN" ++ toString (j.val + 1) else "Q6SER-land"

def stateName (j : Pass) (p : Parity) : String :=
  parityName p ++ ":k" ++ passName j

def bitName (b : Bool) : String := if b then "1" else "0"

/-- Every TDN pass copies the bit and retains its unique pass state. -/
def copyDelta (j : Pass) (b : Bool) : Bool × Pass := (b, j)

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def lo (j : Pass) (p : Parity) (level : Nat) : String :=
  northBase ("lo[" ++ parityName p ++ "," ++ stateName j p ++ "," ++
    toString level ++ "]")

def guideIn (j : Pass) (p : Parity) : String :=
  "c43-r1-guide-in[" ++ parityName p ++ "," ++ passName j ++ "]"

def guideEdge (j : Pass) (p : Parity) (k : Fin 62) : String :=
  "c43-r1-edge[guide," ++ parityName p ++ "," ++ passName j ++ "," ++
    toString k.val ++ "]"

def guideFork (j : Pass) (p : Parity) : String :=
  "c43-r1-guide-fork[" ++ parityName p ++ "," ++ passName j ++ "]"

def resetStart (j : Pass) (p : Parity) : String :=
  "c43-r1-reset-start[" ++ parityName p ++ "," ++ keyName j ++ "]"

def q6serLaunch (p : Parity) : String :=
  northBase ("lo[" ++ parityName p ++ "," ++
    parityName p ++ ":kQ6SER.HEAD,3]")

/-- The gate launch after pass `j`, including the parity flip. -/
def nextLaunch (j : Pass) (p : Parity) : String :=
  if h : j.val < 11 then lo ⟨j.val + 1, by omega⟩ (!p) 3
  else q6serLaunch (!p)

def shearSpelling (crossed : String) (k : Nat) : String :=
  "c43-r1-shear[tdn," ++ crossed ++ "," ++ toString k ++ "]"

@[simp] theorem copyDelta_bit (j : Pass) (b : Bool) :
    (copyDelta j b).1 = b := rfl

@[simp] theorem copyDelta_state (j : Pass) (b : Bool) :
    (copyDelta j b).2 = j := rfl

theorem nextLaunch_last (p : Parity) :
    nextLaunch ⟨11, by omega⟩ p = q6serLaunch (!p) := by
  simp [nextLaunch]

end Tile.Construction.Passes.Tdn.Core



end

-- source: Tile.Construction.Passes.Tdm.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.Core

abbrev Pass := Fin 3

abbrev Mode := Bool

abbrev Parity := Bool

/-- The only shared TDM boundaries: a launch into one of the three passes,
or the exit into DELAY. The first launch is supplied by TRV; a later launch is
supplied by the preceding TDM gate. -/
inductive Wire where
  | launch (receiver : Pass) (mode : Mode) (receiverParity : Parity)
  | delay (mode : Mode) (receiverParity : Parity)
  deriving DecidableEq

/-- Exactly the finite connector labels of the 63-tile guide serial path.
The path has an entrance, 62 interior edges, and a fork connector. -/
inductive GuidePort where
  | entrance
  | edge (k : Fin 62)
  | fork
  deriving DecidableEq

/-- Private source spelling, the structured guide connectors, and explicit
shared boundary wires. The source base spelling already determines which
other path edges have equal glue. -/
inductive Label where
  | internal (pass : Pass) (mode : Mode) (base : String)
  | guide (pass : Pass) (mode : Mode) (parity : Parity) (port : GuidePort)
  | wire (w : Wire)
  deriving DecidableEq

/-- `mode_tile`: blank faces stay blank; a present source face gets one mode
suffix. The gate is handled separately because its launch is restored after
the route is mode-suffixed. -/
def modeSpell (mode : Mode) (base : String) : String :=
  base ++ (if mode then "~T" else "~D")

/-- Source state/key and parity renderers for guide labels. The actual guide
edges are `rlab("edge", "guide", pi, "TDM.j", k)` from
`c43_r1_r2_seam.py:313-329` and `c43_r1_restart_concrete.py:128-146`.
The read bit is absent from all three guide labels. -/
def passName (pass : Pass) : String := "TDM." ++ toString (pass.val + 1)

def parityName (parity : Parity) : String := if parity then "o" else "e"

/-- Exact source serialization of the guide connector before the mode suffix.
It is used only by the external six-face export; physical equality in Lean is
the structured `GuidePort` equality. -/
def guidePortSpell (pass : Pass) (parity : Parity) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ parityName parity ++ "," ++ passName pass ++ "]"
  | .edge k => "c43-r1-edge[guide," ++ parityName parity ++ "," ++ passName pass ++
      "," ++ toString k.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ parityName parity ++ "," ++ passName pass ++ "]"

end Tile.Construction.Passes.Tdm.Core



end

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- The first separator uniquely splits a pair of separator-free prefixes. -/
theorem list_separator_inj {A : Type*} [DecidableEq A] (sep : A)
    (a b c d : List A) (ha : sep ∉ a) (hc : sep ∉ c)
    (h : a ++ sep :: b = c ++ sep :: d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => exact ⟨rfl, List.cons.inj h |>.2⟩
      | cons x xs =>
          have he : sep = x := (List.cons.inj h).1
          exact False.elim (hc (by simp [he]))
  | cons x xs ih =>
      cases c with
      | nil =>
          have he : x = sep := (List.cons.inj h).1
          exact False.elim (ha (by simp [he]))
      | cons y ys =>
          obtain ⟨hxy,htail⟩ := List.cons.inj h
          obtain ⟨hprefix,hsuffix⟩ := ih ys
            (fun hm => ha (List.mem_cons_of_mem x hm))
            (fun hm => hc (List.mem_cons_of_mem y hm)) htail
          exact ⟨by rw [hxy,hprefix], hsuffix⟩

/-- Equality of serialized fields reflects equality of both fields when
the delimiter does not occur in the first field. -/
theorem string_separator_inj (sep : Char) (a b c d : String)
    (ha : sep ∉ a.toList) (hc : sep ∉ c.toList)
    (h : a ++ String.singleton sep ++ b = c ++ String.singleton sep ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append, String.toList_singleton,
    List.append_assoc, List.cons_append, List.nil_append] at ht
  obtain ⟨hfirst,hrest⟩ := list_separator_inj sep a.toList b.toList c.toList d.toList ha hc ht
  exact ⟨String.toList_injective hfirst, String.toList_injective hrest⟩

/-- A nondigit delimiter cannot occur in a rendered natural number. -/
theorem nat_separator_absent (n : Nat) (sep : Char) (hsep : sep.isDigit = false) :
    sep ∉ (toString n).toList := by
  intro hm
  have hd : sep.isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  simp [hsep] at hd

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Passes.Delay.StateView
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StateView

open Tile.Construction.Passes.Delay.Control

abbrev StateView := Tile.Construction.Passes.Delay.Control.StateView

def view (s : DState) : StateView := s.val

abbrev stateName := Tile.Construction.Passes.Delay.Control.stateName

end Tile.Construction.Passes.Delay.StateView



end

-- source: Tile.Construction.Passes.Lift.Lft1Spelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Control

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

def paritySpell : Parity → String
  | .even => "e"
  | .odd => "o"

def bitSpell (b : Bool) : String := if b then "1" else "0"

structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq, Repr

def transitionOf (p : Parity) (s : State) (b : Bool) : Transition where
  parity := p
  current := s
  readBit := b
  writtenBit := written s b
  next := step s b

/-- The state token passed to `c3_row_repair`: parity is part of the private
station state, while the bounded control name remains the source LFT1 name. -/
def sourceStateName (p : Parity) (s : State) : String :=
  paritySpell p ++ ":k" ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s

def transitionTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ sourceStateName tr.parity tr.current ++
    "," ++ bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++
    "," ++ sourceStateName tr.parity tr.next

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq, Repr

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

inductive NorthPort where
  | lo (parity : Parity) (state : State) (level : Nat)
  | ln (parity : Parity) (state : State) (edge : Fin 2)
  | bi (parity : Parity) (state : State)
  | cp (parity : Parity) (state : State)
  | branch (parity : Parity) (state : State) (bit : Bool)
  | q (parity : Parity) (state : State) (bit : Bool)
  | d (parity : Parity) (state : State) (bit : Bool)
  | sa (parity : Parity) (state : State) (readBit : Bool)
  | store (transition : Transition) (edge : StoreEdge)
  | northPath (transition : Transition) (edge : Nat)
  | evenJog (transition : Transition) (edge : Fin 2)
  | evenDrop (transition : Transition) (edge : Fin 2)
  | oddRepair (transition : Transition) (edge : Nat)
  | returnPath (transition : Transition) (edge : Nat)
  | bridge (transition : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq, Repr

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n.val ++ "]"
  | .bi p s => northBase <|
      "bi[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .cp p s => northBase <|
      "cp[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionTuple tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionTuple tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

inductive GuidePort where
  | entrance | edge (i : Fin 62) | fork
  deriving DecidableEq, Repr

/-- Guide spellings use the target driver's unprefixed LFT1 state name, as in
`native_and_guide`; the parity-private `e:k`/`o:k` token is confined to the
north17 station. -/
def guidePortSpell (p : Parity) (next : State) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName next ++ "]"
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName next ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName next ++ "]"

def resetTokenSpell (s : State) : String :=
  match finalKey s with
  | some .D => "LFT1D"
  | some .T => "LFT1T"
  | some .dormantBad => "dormant-bad"
  | none => "dormant-" ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s

def resetStartSpell (p : Parity) (s : State) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetTokenSpell s ++ "]"

end Tile.Construction.Passes.Lift.Lft1Spelling



end

-- source: Tile.Construction.Passes.Lift.Lft1Reader
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

set_option backward.isDefEq.respectTransparency false in
inductive Role where
  | lu | ln | pb | bl | en | branch | branchBack | branchLow
  deriving DecidableEq, Fintype

def branchY (b : Bool) : Int := if b then 2 else 0

def readerPos (b : Bool) : Role → Position 3
  | .lu => pos (-1) 1 1
  | .ln => pos 0 1 1
  | .pb => pos 1 1 1
  | .bl => pos 1 1 0
  | .en => pos 2 1 0
  | .branch => pos 2 (branchY b) 0
  | .branchBack => pos 1 (branchY b) 0
  | .branchLow => pos 1 (if b then 3 else -1) 0

def readerTile (p : Parity) (s : State) (b : Bool) :
    Role → PhysicalTile 3 String
  | .lu => fun e =>
      if e = zm then some (northPortSpell (.lo p s 3))
      else if e = xp then some (northPortSpell (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (northPortSpell (.ln p s 0))
      else if e = xp then some (northPortSpell (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (northPortSpell (.ln p s 1))
      else if e = zm then some (northPortSpell (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (northPortSpell (.bi p s))
      else if e = xp then some (northPortSpell (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (northPortSpell (.cp p s))
      else if e = ym then some (northPortSpell (.branch p s false))
      else if e = yp then some (northPortSpell (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (northPortSpell (.branch p s b))
      else if e = xm then some (northPortSpell (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (northPortSpell (.q p s b))
      else if e = (if b then yp else ym) then some (northPortSpell (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (northPortSpell (.d p s b))
      else if e = xm then some (northPortSpell (.sa p s b)) else none

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile p s b role)

end Tile.Construction.Passes.Lift.Lft1Reader



end

-- source: Tile.Construction.Passes.Delay.West
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.West

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

/-- The two shared boundary wires and the twenty-nine internal edges. -/
inductive WestPort where
  | entrance
  | edge (k : Fin 29)
  | arrive
  deriving DecidableEq

/-- Physical label identity: mode, parity and reset key, but no station number. -/
structure WestLabel where
  mode : Mode
  parity : Parity
  key : DKey
  port : WestPort
  deriving DecidableEq

def incoming (i : Fin 30) : WestPort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 30) : WestPort :=
  if h : i.val + 1 < 30 then .edge ⟨i.val, by omega⟩ else .arrive

def label (μ : Mode) (p : Parity) (k : DKey) (g : WestPort) : WestLabel :=
  ⟨μ, p, k, g⟩

def continuing : DKey → Bool
  | .idle _ => true
  | .deposit _ _ _ false => true
  | _ => false

/-- A west tile's `xp` receives from its east neighbor and its `xm` emits
to the west neighbor. All other faces are blank. -/
def westTile (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    PhysicalTile 3 WestLabel := fun e =>
  if e = xp then some (label μ p k (incoming i))
  else if e = xm then some (label μ p k (outgoing i))
  else none

end Tile.Construction.Passes.Delay.West



end

-- source: Tile.Construction.Passes.Fan.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Core

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

abbrev Parity := Bool

abbrev Bay := Fin 3

/-- The source `fan_machine` control states. The generated `FAN0.i` names
are a derived rank, not the primary control type. -/
inductive State where
  | data (seen : Bool) (phase : Fin 6)
  | dead
  | done
  | header
  | symbol (phase : Fin 6) (equalSoFar : Bool)
  deriving DecidableEq, Fintype

def stateRank : State → Fin 27
  | .data false phase => ⟨phase.val, by omega⟩
  | .data true phase => ⟨6 + phase.val, by omega⟩
  | .dead => 12
  | .done => 13
  | .header => 14
  | .symbol phase false => ⟨15 + 2 * phase.val, by omega⟩
  | .symbol phase true => ⟨16 + 2 * phase.val, by omega⟩

def stateName (s : State) : String := "FAN0." ++ toString (stateRank s).val

def stateSourceName (p : Parity) (s : State) : String :=
  (if p then "o" else "e") ++ ":k" ++ stateName s

def bitSpell (b : Bool) : String := if b then "1" else "0"

/-- The source transition tuple carried only by labels that spell the whole
transition. Reader labels such as `lo` and `ln` use their smaller keys. -/
structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq

inductive StoreEdge where
  | saSa2
  | saSb
  | sbSc
  deriving DecidableEq

/-- Exact key grammar of `row.cell` after north17's base relabel and R1's
private relabel. `lo` uses the state at that face: current at a LU, successor
at the preceding return end. No tile role or occurrence is part of a key. -/
inductive NorthPort where
  | lo (parity : Parity) (state : State) (level : Nat)
  | ln (parity : Parity) (state : State) (edge : Fin 2)
  | bi (parity : Parity) (state : State)
  | cp (parity : Parity) (state : State)
  | branch (parity : Parity) (state : State) (bit : Bool)
  | q (parity : Parity) (state : State) (bit : Bool)
  | d (parity : Parity) (state : State) (bit : Bool)
  | sa (parity : Parity) (state : State) (readBit : Bool)
  | store (transition : Transition) (edge : StoreEdge)
  | northPath (transition : Transition) (edge : Nat)
  | evenJog (transition : Transition) (edge : Fin 2)
  | evenDrop (transition : Transition) (edge : Fin 2)
  | oddRepair (transition : Transition) (edge : Nat)
  | returnPath (transition : Transition) (edge : Nat)
  | bridge (transition : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

inductive GuidePort where
  | entrance
  | edge (i : Fin 62)
  | fork
  deriving DecidableEq

inductive ExcursionPort where
  | entrance
  | edge (i : Nat)
  | exit
  deriving DecidableEq

inductive ResetKey where
  | live
  | dormant (state : State)
  deriving DecidableEq

/-- The source west chain has one entrance, 29 internal edges and one exit.
The same connectors are reused at every translated station. -/
inductive WestPort where
  | entrance
  | edge (i : Fin 29)
  | arrive
  deriving DecidableEq

/-- Local ports of `release_route`. Edge numbers are local to one tail,
lower phase, or head; translated station occurrences reuse the same port. -/
inductive RoutePort where
  | tailEdge (i : Nat)
  | tailFork
  | lowerStart (first : Bool)
  | upperStart
  | lowerEdge (first : Bool) (i : Nat)
  | headEdge (i : Nat)
  deriving DecidableEq

/-- A label records its source identity, not the occurrence of a tile. The
`bfLaunch` label has no bay tag: all three FAN gates expose the same OUT
launcher type at their translated bay positions. -/
inductive Label where
  | north (port : NorthPort)
  | guide (p : Parity) (next : State) (port : GuidePort)
  | excursion (p : Parity) (state : State) (bit : Bool) (port : ExcursionPort)
  | resetStart (p : Parity) (key : ResetKey)
  | west (p : Parity) (port : WestPort)
  | route (p : Parity) (port : RoutePort)
  | gateWire (p : Parity) (bay : Bay)
  | bfLaunch (receiverParity : Parity)
  | bfReaderStart (receiverParity : Parity)
  deriving DecidableEq

/-- Exact source pre-prefix spelling of the west connector. `pfx` inserts
`FAN0:` after `c43-r1-`, then `fan.release_route` has already appended
`#FAN0.OUT` to all west faces. -/
def paritySpell (p : Parity) : String := if p then "o" else "e"

/-- Source bay names are `0,1,3`, while `Bay` has three indices. -/
def bayName (k : Bay) : Nat :=
  if k.val = 0 then 0 else if k.val = 1 then 1 else 3

def gateWireSpell (p : Parity) (k : Bay) : String :=
  "c43-r1-FAN0:fan-gate[" ++ paritySpell p ++ "," ++
    toString (bayName k) ++ "]#FAN0.OUT"

def westPortSpell (p : Parity) : WestPort → String
  | .entrance => "c43-r1-FAN0:reset-west-in[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .edge i => "c43-r1-FAN0:edge[west," ++ paritySpell p ++ "," ++
      toString i.val ++ "]#FAN0.OUT"
  | .arrive => "c43-r1-FAN0:reset-arrive[" ++ paritySpell p ++ "]#FAN0.OUT"

def westIncoming (i : Fin 30) : WestPort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def westOutgoing (i : Fin 30) : WestPort :=
  if h : i.val + 1 < 30 then .edge ⟨i.val, by omega⟩ else .arrive

/-- The source `west_chain` tile `i`, from east to west. Only its `xp` and
`xm` faces are nonblank. -/
def westTile (p : Parity) (i : Fin 30) : PhysicalTile 3 Label := fun e =>
  if e = xp then some (.west p (westIncoming i))
  else if e = xm then some (.west p (westOutgoing i))
  else none

def westFamily : Tile.Construction.Family.Family Label where
  Index := Parity × Fin 30
  gen := fun x => westTile x.1 x.2

/-- Frozen bay offsets from the generator's `geom.Z` override. -/
def bayZ (k : Bay) : Int :=
  if k.val = 0 then 0 else if k.val = 1 then -21 else -42

/-- A FAN gate receives from its same-bay fork and emits the shared BF0
launch for the opposite generation parity. -/
def gateTile (p : Parity) (k : Bay) : PhysicalTile 3 Label := fun e =>
  if e = zm then some (.gateWire p k)
  else if e = zp then some (.bfLaunch (!p))
  else none

/-- The two BF0 launcher tile types explicitly added after the FAN stock
relabel, one for each receiver parity. Their source `R1_LU` has only these
two nonblank faces, independently of its read bit. -/
def bfLauncherTile (q : Parity) : PhysicalTile 3 Label := fun e =>
  if e = zm then some (.bfLaunch q)
  else if e = xp then some (.bfReaderStart q)
  else none

def bfLauncherFamily : Tile.Construction.Family.Family Label where
  Index := Parity
  gen := bfLauncherTile

end Tile.Construction.Passes.Fan.Core

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Core

abbrev Output := Bool × Bool × Bool

def copyOutput (b : Bool) : Output := (b, b, b)

/-- `D_HEAD = (0,1,0,1)` in the source; phases beyond three are control
phases and do not use this predicate. -/
def headerDigit (phase : Fin 6) : Bool := decide (phase.val % 2 = 1)

/-- `E_SYM = (0,0,1,0,0,0)` in the source. -/
def symbolDigit (phase : Fin 6) : Bool := decide (phase.val = 2)

def nextPhase (phase : Fin 6) (h : phase.val < 5) : Fin 6 :=
  ⟨phase.val + 1, by omega⟩

/-- Exact word-level FAN transition. `data` stores the first dictionary bit;
its phase four emits `(0,seen,1)`. `symbol` tests the six-bit equality word.
`header`, `done`, and `dead` preserve the read bit in all three bays. -/
def step : State → Bool → Output × State
  | .header, true => (copyOutput true, .data false 0)
  | .header, false => (copyOutput false, .dead)
  | .data seen phase, bit =>
      if h : phase.val < 4 then
        (copyOutput bit,
          if bit = headerDigit phase then
            .data seen (nextPhase phase (by omega)) else .dead)
      else if h4 : phase.val = 4 then
        ((false, seen, true), .data seen (nextPhase phase (by omega)))
      else
        (copyOutput bit,
          if bit = false then
            if seen then .symbol 0 true else .data true 0
          else .dead)
  | .symbol phase equalSoFar, bit =>
      let equalNow := equalSoFar && (bit == symbolDigit phase)
      if h : phase.val < 5 then
        (copyOutput bit, .symbol (nextPhase phase h) equalNow)
      else
        (copyOutput bit, if equalNow then .done else .symbol 0 true)
  | .done, bit => (copyOutput bit, .dead)
  | .dead, bit => (copyOutput bit, .dead)

def output (s : State) (bit : Bool) : Output := (step s bit).1

def nextState (s : State) (bit : Bool) : State := (step s bit).2

def transition (p : Parity) (s : State) (bit : Bool) : Transition where
  parity := p
  current := s
  readBit := bit
  writtenBit := (output s bit).1
  next := nextState s bit

end Tile.Construction.Passes.Fan.StructuralMachine

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStateCode

open Tile.Construction.Passes.Fan.Core

/-- Decode a source FAN rank: six unseen data phases, six seen data phases,
three terminal/header states, then six symbol phases with their equality bit. -/
def stateOfRank (k : Fin 27) : State :=
  if h₀ : k.val < 6 then
    .data false ⟨k.val, h₀⟩
  else if h₁ : k.val < 12 then
    .data true ⟨k.val - 6, by omega⟩
  else if k.val = 12 then .dead
  else if k.val = 13 then .done
  else if k.val = 14 then .header
  else
    .symbol ⟨(k.val - 15) / 2, by omega⟩
      (decide ((k.val - 15) % 2 = 1))

/-- Decoding the rank of a semantic FAN state recovers that state. This is
the semantic side of the physical `FAN0.i` label correspondence. -/
theorem stateOfRank_stateRank (s : State) : stateOfRank (stateRank s) = s := by
  cases s with
  | data seen phase =>
      cases seen <;> simp [stateOfRank, stateRank] <;> omega
  | dead => simp [stateOfRank, stateRank]
  | done => simp [stateOfRank, stateRank]
  | header => simp [stateOfRank, stateRank]
  | symbol phase equalSoFar =>
      cases equalSoFar with
      | false =>
          have h₀ : ¬ (15 + 2 * phase.val < 6) := by omega
          have h₁ : ¬ (15 + 2 * phase.val < 12) := by omega
          have h₂ : 15 + 2 * phase.val ≠ 12 := by omega
          have h₃ : 15 + 2 * phase.val ≠ 13 := by omega
          have h₄ : 15 + 2 * phase.val ≠ 14 := by omega
          have hd : (15 + 2 * phase.val - 15) / 2 = phase.val := by omega
          have hm : (15 + 2 * phase.val - 15) % 2 ≠ 1 := by omega
          simp [stateOfRank, stateRank, h₀, h₁, h₂, h₃, h₄, hd, hm]
      | true =>
          have h₀ : ¬ (16 + 2 * phase.val < 6) := by omega
          have h₁ : ¬ (16 + 2 * phase.val < 12) := by omega
          have h₂ : 16 + 2 * phase.val ≠ 12 := by omega
          have h₃ : 16 + 2 * phase.val ≠ 13 := by omega
          have h₄ : 16 + 2 * phase.val ≠ 14 := by omega
          have hd : (16 + 2 * phase.val - 15) / 2 = phase.val := by omega
          have hm : (16 + 2 * phase.val - 15) % 2 = 1 := by omega
          simp [stateOfRank, stateRank, h₀, h₁, h₂, h₃, h₄, hd, hm]

/-- Every rank in `Fin 27` is the exact code of its decoded semantic state;
in particular the physical rank has no default or missing state. -/
theorem stateRank_stateOfRank (k : Fin 27) : stateRank (stateOfRank k) = k := by
  apply Fin.ext
  simp only [stateOfRank]
  split_ifs <;> simp [stateRank] <;>
    (first | omega | (by_cases h : (k.val - 15) % 2 = 1 <;> simp [h, stateRank] <;> omega))

/-- The semantic FAN state/rank bijection used by the structural driver. -/
def stateEquivRank : State ≃ Fin 27 where
  toFun := stateRank
  invFun := stateOfRank
  left_inv := stateOfRank_stateRank
  right_inv := stateRank_stateOfRank

end Tile.Construction.Passes.Fan.StructuralStateCode



end

-- source: Tile.Construction.Passes.Delay.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West

structure Transition where
  parity : Parity
  current : DState
  readBit : Bool
  writtenBit : Bool
  next : DState
  deriving DecidableEq

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq

/-- The north17 base port spelling before the `~mode` suffix. Reader labels
use the smaller state/bit keys; store and return labels use the full edge. -/
inductive NorthPort where
  | lo (parity : Parity) (state : DState) (level : Nat)
  | ln (parity : Parity) (state : DState) (edge : Fin 2)
  | bi (parity : Parity) (state : DState)
  | cp (parity : Parity) (state : DState)
  | branch (parity : Parity) (state : DState) (bit : Bool)
  | q (parity : Parity) (state : DState) (bit : Bool)
  | d (parity : Parity) (state : DState) (bit : Bool)
  | sa (parity : Parity) (state : DState) (readBit : Bool)
  | store (transition : Transition) (edge : StoreEdge)
  | northPath (transition : Transition) (edge : Nat)
  | evenJog (transition : Transition) (edge : Fin 2)
  | evenDrop (transition : Transition) (edge : Fin 2)
  | oddRepair (transition : Transition) (edge : Nat)
  | returnPath (transition : Transition) (edge : Nat)
  | bridge (transition : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

inductive GuidePort where
  | entrance | edge (i : Fin 62) | fork
  deriving DecidableEq

inductive ExcursionPort where
  | entrance | edge (i : Nat) | exit
  deriving DecidableEq

/-- The generated `DKey.dormant` collapses several distinct source dead
reset wires.  A station fork retains its target state for those wires;
live return routes continue to use the canonical reset key. -/
inductive ResetToken where
  | live (key : DKey)
  | dormant (state : DState)
  deriving DecidableEq

def resetToken (s : DState) : ResetToken :=
  match keyOf s with
  | .dormant => .dormant s
  | key => .live key

/-- Local source serial wires.  A reset key and mode are attached at the
outer `Label.route` constructor, so translated copies reuse these keys. -/
inductive RoutePort where
  | tailEdge (i : Nat)
  | tailFork
  | lowerStart (first : Bool)
  | upperStart
  | lowerEdge (first : Bool) (i : Nat)
  | headEdge (i : Nat)
  | excursionEdge (i : Nat)
  deriving DecidableEq

inductive Label where
  | north (mode : Mode) (port : NorthPort)
  | guide (mode : Mode) (parity : Parity) (next : DState) (port : GuidePort)
  | excursion (mode : Mode) (parity : Parity) (key : DKey)
      (port : ExcursionPort)
  | resetStart (mode : Mode) (parity : Parity) (key : ResetToken)
  | west (port : WestLabel)
  | route (mode : Mode) (parity : Parity) (key : DKey) (port : RoutePort)
  | gate (mode : Mode) (launchParity : Parity)
  deriving DecidableEq

end Tile.Construction.Passes.Delay.Core



end

-- source: Tile.Construction.Passes.Fan.Spelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Spelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

def sourceTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ stateSourceName tr.parity tr.current ++ "," ++
    bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++ "," ++
    stateSourceName tr.parity tr.next

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

def northBase (raw : String) : String :=
  "c43-r1-FAN0:north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "," ++ toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "," ++ toString n.val ++ "]"
  | .bi p s => northBase <| "bi[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .cp p s => northBase <| "cp[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .branch p s b => northBase <| "branch[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <| "q[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <| "d[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <| "sa[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ sourceTuple tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ sourceTuple tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ sourceTuple tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-FAN0:north[north17[bridge," ++ sourceTuple tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def guidePortSpell (p : Parity) (s : State) : GuidePort → String
  | .entrance => "c43-r1-FAN0:guide-in[" ++ paritySpell p ++ "," ++ stateName s ++ "]"
  | .edge i => "c43-r1-FAN0:edge[guide," ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-FAN0:guide-fork[" ++ paritySpell p ++ "," ++ stateName s ++ "]"

def excursionPortSpell (p : Parity) (s : State) (b : Bool) : ExcursionPort → String
  | .entrance => "c43-r1-FAN0:fanx-in[" ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "]"
  | .edge i => "c43-r1-FAN0:edge[fanx," ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "," ++ toString i ++ "]"
  | .exit => "c43-r1-FAN0:fanx-out[" ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "]"

def resetKeySpell : ResetKey → String
  | .live => "FAN0.OUT"
  | .dormant s => "dormant-" ++ stateName s

def routePortSpell (p : Parity) : RoutePort → String
  | .tailEdge i => "c43-r1-FAN0:edge[tail," ++ paritySpell p ++ "," ++
      toString i ++ "]#FAN0.OUT"
  | .tailFork => "c43-r1-FAN0:reset-tail-fork[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .lowerStart first => "c43-r1-FAN0:reset-lower[" ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "]#FAN0.OUT"
  | .upperStart => "c43-r1-FAN0:reset-upper[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .lowerEdge first i => "c43-r1-FAN0:edge[fanlower," ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "," ++
      toString i ++ "]#FAN0.OUT"
  | .headEdge i => "c43-r1-FAN0:edge[fanhead," ++ paritySpell p ++
      "," ++ toString i ++ "]#FAN0.OUT"

def spell : Label → String
  | .north g => northPortSpell g
  | .guide p s g => guidePortSpell p s g
  | .excursion p s b g => excursionPortSpell p s b g
  | .resetStart p key => "c43-r1-FAN0:reset-start[" ++ paritySpell p ++
      "," ++ resetKeySpell key ++ "]"
  | .west p g => westPortSpell p g
  | .route p g => routePortSpell p g
  | .gateWire p k => gateWireSpell p k
  | .bfLaunch p => "c43-r1-BF0:north[north17[base,lo[" ++
      paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,3]]]"
  | .bfReaderStart p => "c43-r1-BF0:north[north17[base,ln[" ++
      paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,0]]]"

end Tile.Construction.Passes.Fan.Spelling

set_option autoImplicit false



end

-- source: Tile.Construction.Passes.Delay.Store
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Store

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

def sourceStartY (b : Bool) : Int := if b then 3 else -1

def sourceStoreY (w : Bool) : Int := if w then 16 else 18

def storeX (p : Parity) : Int := if p == .odd then -1 else 0

def northRunCount (b w : Bool) : Nat :=
  if b then (if w then 12 else 14) else (if w then 16 else 18)

def tile2 (d₁ : Direction 3) (g₁ : Tile.Construction.Passes.Delay.Core.Label)
    (d₂ : Direction 3) (g₂ : Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def transitionOf (p : Parity) (s : DState) (b : Bool) : Transition :=
  ⟨p, s, b, (delta s b).1, (delta s b).2⟩

def startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  if p == .odd then
    tile2 xp (.north μ (.sa p s b)) xm (.north μ (.store tr .saSa2))
  else
    tile2 xp (.north μ (.sa p s b)) zp (.north μ (.store tr .saSb))

def startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 xp (.north μ (.store tr .saSa2)) zp (.north μ (.store tr .saSb))

def bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 zm (.north μ (.store tr .saSb)) zp (.north μ (.store tr .sbSc))

def northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 zm (.north μ (.store tr .sbSc)) yp (.north μ (.northPath tr 0))

def northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 ym (.north μ (.northPath tr i.val))
    yp (.north μ (.northPath tr (i.val + 1)))

def evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  let k := northRunCount b (delta s b).1
  [(pos 0 y 2, tile2 ym (.north μ (.northPath tr k)) xp (.north μ (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (.north μ (.evenJog tr 0)) xp (.north μ (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (.north μ (.evenJog tr 1)) zm (.north μ (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (.north μ (.evenDrop tr 0)) zm (.north μ (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (.north μ (.evenDrop tr 1)) xp (.north μ (.returnPath tr 0)))]

def oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  let k := northRunCount b (delta s b).1
  [(pos (-1) y 2, tile2 ym (.north μ (.northPath tr k)) zm (.north μ (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (.north μ (.oddRepair tr 0)) xp (.north μ (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (.north μ (.oddRepair tr 1)) xp (.north μ (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (.north μ (.oddRepair tr 2)) xp (.north μ (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (.north μ (.oddRepair tr 3)) zm (.north μ (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (.north μ (.oddRepair tr 4)) xp (.north μ (.returnPath tr 0)))]

def rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile μ p s b)] ++
    (if p == .odd then [(pos (-1) ys 0, startSecondTile μ p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile μ p s b),
     (pos x ys 2, northCornerTile μ p s b)]
  let run := (List.finRange (northRunCount b (delta s b).1)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile μ p s b i)
  start ++ run ++
    if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b

end Tile.Construction.Passes.Delay.Store



end

-- source: Tile.Construction.Passes.Lift.Lft1Store
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Store

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

abbrev sourceStartY := Tile.Construction.Passes.Delay.Store.sourceStartY

abbrev sourceStoreY := Tile.Construction.Passes.Delay.Store.sourceStoreY

abbrev northRunCount := Tile.Construction.Passes.Delay.Store.northRunCount

def storeX (p : Parity) : Int := if p = .odd then -1 else 0

def tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) : PhysicalTile 3 String := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def startTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  if p = .odd then
    tile2 xp (northPortSpell (.sa p s b)) xm (northPortSpell (.store tr .saSa2))
  else
    tile2 xp (northPortSpell (.sa p s b)) zp (northPortSpell (.store tr .saSb))

def startSecondTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 xp (northPortSpell (.store tr .saSa2)) zp (northPortSpell (.store tr .saSb))

def bridgeStartTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 zm (northPortSpell (.store tr .saSb)) zp (northPortSpell (.store tr .sbSc))

def northCornerTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 zm (northPortSpell (.store tr .sbSc)) yp (northPortSpell (.northPath tr 0))

def northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (written s b))) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 ym (northPortSpell (.northPath tr i.val))
    yp (northPortSpell (.northPath tr (i.val + 1)))

def evenTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let k := northRunCount b (written s b)
  [(pos 0 y 2, tile2 ym (northPortSpell (.northPath tr k))
      xp (northPortSpell (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (northPortSpell (.evenJog tr 0))
      xp (northPortSpell (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (northPortSpell (.evenJog tr 1))
      zm (northPortSpell (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (northPortSpell (.evenDrop tr 0))
      zm (northPortSpell (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (northPortSpell (.evenDrop tr 1))
      xp (northPortSpell (.returnPath tr 0)))]

def oddTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let k := northRunCount b (written s b)
  [(pos (-1) y 2, tile2 ym (northPortSpell (.northPath tr k))
      zm (northPortSpell (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (northPortSpell (.oddRepair tr 0))
      xp (northPortSpell (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (northPortSpell (.oddRepair tr 1))
      xp (northPortSpell (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (northPortSpell (.oddRepair tr 2))
      xp (northPortSpell (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (northPortSpell (.oddRepair tr 3))
      zm (northPortSpell (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (northPortSpell (.oddRepair tr 4))
      xp (northPortSpell (.returnPath tr 0)))]

def rawStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile p s b)] ++
    (if p = .odd then [(pos (-1) ys 0, startSecondTile p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile p s b),
     (pos x ys 2, northCornerTile p s b)]
  let run := (List.finRange (northRunCount b (written s b))).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile p s b i)
  start ++ run ++ if p = .odd then oddTerminal p s b else evenTerminal p s b

end Tile.Construction.Passes.Lift.Lft1Store



end


