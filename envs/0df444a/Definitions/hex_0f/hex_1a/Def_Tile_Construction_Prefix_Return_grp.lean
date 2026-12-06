-- Prove2me | Definitions.hex_0f.hex_1a.Def_Tile_Construction_Prefix_Return_grp
-- name    : Tile_Construction_Prefix_Return_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:40:46.534526+00:00
-- url     : https://prove2.me/theorems/0f1a9f0e-382d-4ced-8767-351b4ad1e378
-- title:
--   Prefix.Return and 5 more modules
-- statement:
--   Definition layer of 6 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.State`, `Tile.Construction.Prefix.Transition`, `Tile.Construction.Prefix.ProbeState`, `Tile.Construction.Prefix.InventoryRepair`, `Tile.Construction.Prefix.Index`, `Tile.Construction.Prefix.Return`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/State.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Transition.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeState.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/InventoryRepair.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Index.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Return.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_09.hex_d8.Def_Tile_Construction_Family_SeedFrozenRoots_grp
import Mathlib.Tactic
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- source: Tile.Construction.Prefix.State
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.State

abbrev Word := List Bool

def bitWord (x : Bool) : Word := [false, false, false, false, x, false]

def separatorWord (x : Bool) : Word := [false, false, false, true, x, false]

def directionWord (x : Bool) : Word := [false, true, false, true, x, false]

def endWord : Word := [false, false, true, false, false, false]

inductive BodySymbol where
  | boundary (mark dagger : Bool)
  | segment (bit : Bool)
  | direction (bit : Bool)
  | flag (a b c d e : Bool)
  deriving DecidableEq, Fintype

def bodyWord : BodySymbol → Word
  | .boundary mark dagger => [false, false, true, true, mark, dagger]
  | .segment bit => [false, true, false, false, bit, false]
  | .direction bit => directionWord bit
  | .flag a b c d e => [true, a, b, c, d, e]

/-- Strict prefixes: a complete six-bit word is consumed before the next
control state is entered. -/
def prefixes (words : Finset Word) : Finset Word :=
  words.biUnion fun w => (Finset.range 6).image w.take

abbrev Prefix (words : Finset Word) := {p : Word // p ∈ prefixes words}

instance (words : Finset Word) : Fintype (Prefix words) :=
  Finset.fintypeCoeSort (prefixes words)

def bitWords : Finset Word := {bitWord false, bitWord true}

def separatorWords : Finset Word := {separatorWord false, separatorWord true}

def directionWords : Finset Word := {directionWord false, directionWord true}

def bodyWords : Finset Word :=
  insert (separatorWord false) (Finset.univ.image bodyWord)

def bitOrSeparator : Finset Word := bitWords ∪ separatorWords

def bitOrZeroSeparator : Finset Word := insert (separatorWord false) bitWords

def endWords : Finset Word := {endWord}

/-- At the fifteenth counter, an S with a one mark cannot start another
counter. This removes exactly the otherwise reachable `p00011` B state. -/
def counterWords (i : Fin 15) : Finset Word :=
  if i.val = 14 then bitOrZeroSeparator else bitOrSeparator

/-- A direct rendering of the source's phase, counter, saved bit, and legal
current-symbol prefix. The counter is zero-based only inside `Fin 15`; its
source state spelling below uses one-based counter numbers. -/
inductive State where
  | head
  | bad
  | done
  | d0 (p : Prefix directionWords)
  | d1 (p : Prefix directionWords)
  | mark (p : Prefix separatorWords)
  | a (i : Fin 15) (saved : Bool) (p : Prefix bitWords)
  | b (i : Fin 15) (p : Prefix (counterWords i))
  | body (p : Prefix bodyWords)
  | probe (p : Prefix bitOrZeroSeparator)
  | ending (p : Prefix endWords)
  deriving DecidableEq, Fintype

def bitsCode : Word → String
  | [] => ""
  | false :: xs => "0" ++ bitsCode xs
  | true :: xs => "1" ++ bitsCode xs

def sourceName : State → String
  | .head => "Q6SER.HEAD"
  | .bad => "Q6SER.BAD"
  | .done => "Q6SER.DONE.15.0.p"
  | .d0 p => "Q6SER.D0.0.0.p" ++ bitsCode p.1
  | .d1 p => "Q6SER.D1.0.0.p" ++ bitsCode p.1
  | .mark p => "Q6SER.MARK.0.0.p" ++ bitsCode p.1
  | .a i saved p => "Q6SER.A." ++ toString (i.val + 1) ++ "." ++
      (if saved then "1" else "0") ++ ".p" ++ bitsCode p.1
  | .b i p => "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1
  | .body p => "Q6SER.BODY.15.0.p" ++ bitsCode p.1
  | .probe p => "Q6SER.P.15.0.p" ++ bitsCode p.1
  | .ending p => "Q6SER.E.15.0.p" ++ bitsCode p.1

end Tile.Construction.Prefix.State



end

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem nil_mem_prefixes_of_mem (words : Finset Word) (w : Word)
    (hw : w ∈ words) : [] ∈ prefixes words := by
  unfold prefixes
  apply Finset.mem_biUnion.mpr
  refine ⟨w, hw, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨0, by simp, by simp⟩

def emptyDirection : Prefix directionWords := ⟨[], by decide⟩

def emptySeparator : Prefix separatorWords := ⟨[], by decide⟩

def emptyBit : Prefix bitWords := ⟨[], by decide⟩

def emptyBody : Prefix bodyWords :=
  ⟨[], nil_mem_prefixes_of_mem bodyWords (separatorWord false)
    (by simp [bodyWords])⟩

def emptyProbe : Prefix bitOrZeroSeparator := ⟨[], by decide⟩

def emptyEnd : Prefix endWords := ⟨[], by decide⟩

def emptyCounter (i : Fin 15) : Prefix (counterWords i) := by
  refine ⟨[], ?_⟩
  apply nil_mem_prefixes_of_mem _ (bitWord false)
  by_cases h : i.val = 14
  · simp [counterWords, h, bitOrZeroSeparator, bitWords]
  · simp [counterWords, h, bitOrSeparator, bitWords]

def bools : List Bool := [false, true]

def bitOptions : List Word := bools.map bitWord

def separatorOptions : List Word := bools.map separatorWord

def directionOptions : List Word := bools.map directionWord

def bitOrSeparatorOptions : List Word := bitOptions ++ separatorOptions

def bitOrZeroSeparatorOptions : List Word := bitOptions ++ [separatorWord false]

def counterOptions (i : Fin 15) : List Word :=
  if i.val = 14 then bitOrZeroSeparatorOptions else bitOrSeparatorOptions

def bodyOptions : List Word :=
  [separatorWord false] ++
    (bools.flatMap fun m => bools.map fun d => bodyWord (.boundary m d)) ++
    (bools.map fun x => bodyWord (.segment x)) ++
    (bools.map fun x => bodyWord (.direction x)) ++
    (bools.flatMap fun a => bools.flatMap fun b =>
      bools.flatMap fun c => bools.flatMap fun d =>
        bools.map fun e => bodyWord (.flag a b c d e))

/-- One source symbol's BODY transformation: clear a boundary's selection
fields or a flag's selection fields; copy direction and segment symbols. -/
def bodyOutput : Word → Word
  | [false, false, true, true, _, _] =>
      [false, false, true, true, false, false]
  | [true, a, b, _, _, e] =>
      [true, a, b, false, false, e]
  | w => w

/-- A generic causal step for one phase's short symbol grammar. The output
comes from a legal completion; source causality ensures all completions
agree at the current position. The corresponding equality is a separate
semantic obligation, not folded into this definition. -/
def symbolStep (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool)
    (output : Word → Word) (continueState : Prefix words → State)
    (finishState : Word → State) : Bool × State := Id.run do
  let seen := p.1 ++ [b]
  let candidates := options.filter fun w => seen <+: w
  match candidates.head? with
  | none => return (b, .bad)
  | some w =>
      let written := (output w).getD p.1.length b
      if h : seen ∈ prefixes words then
        return (written, continueState ⟨seen, h⟩)
      else
        return (written, finishState w)

def isBit (w : Word) : Bool :=
  w == bitWord false || w == bitWord true

def step : State → Bool → Bool × State
  | .head, true => (true, .d0 emptyDirection)
  | .head, false => (false, .bad)
  | .bad, b => (b, .bad)
  | .done, b => (b, .bad)
  | .d0 p, b =>
      symbolStep directionWords directionOptions p b id .d0 (fun _ => .d1 emptyDirection)
  | .d1 p, b =>
      symbolStep directionWords directionOptions p b id .d1 (fun _ => .mark emptySeparator)
  | .mark p, b =>
      symbolStep separatorWords separatorOptions p b (fun _ => separatorWord false) .mark
        (fun _ => .b ⟨0, by decide⟩ (emptyCounter ⟨0, by decide⟩))
  | .a i saved p, b =>
      symbolStep bitWords bitOptions p b (fun _ => bitWord saved) (.a i saved)
        (fun _ => .b i (emptyCounter i))
  | .b i p, b =>
      symbolStep (counterWords i) (counterOptions i) p b
        (fun w => if isBit w then w else separatorWord false) (.b i)
        (fun w => if isBit w then .a i (w.getD 4 false) emptyBit
          else if h : i.val = 14 then .body emptyBody
          else .b ⟨i.val + 1, by omega⟩ (emptyCounter ⟨i.val + 1, by omega⟩))
  | .body p, b =>
      symbolStep bodyWords bodyOptions p b bodyOutput .body
        (fun w => if w == separatorWord false then .probe emptyProbe
          else .body emptyBody)
  | .probe p, b =>
      symbolStep bitOrZeroSeparator bitOrZeroSeparatorOptions p b id .probe
        (fun w => if isBit w then .probe emptyProbe else .ending emptyEnd)
  | .ending p, b =>
      symbolStep endWords [endWord] p b id .ending (fun _ => .done)

/-- The source `classify` test for the double-store and marker route. A BODY prefix
enters that route only once its first three bits are zero. -/
def hasTail : State → Bool
  | .probe _ | .ending _ | .done => true
  | .body p => decide ([false, false, false] <+: p.1)
  | _ => false

/-- The unique source backwrite trigger is the BODY prefix `00` receiving a
zero bit. It precedes the tail classification at that station. -/
def isTrigger : State → Bool → Bool
  | .body p, b => p.1 == [false, false] && !b
  | _, _ => false

def stationClass (s : State) (b : Bool) : Nat :=
  if isTrigger s b then 2 else if hasTail s then 1 else 0

end Tile.Construction.Prefix.Transition



end

-- source: Tile.Construction.Prefix.ProbeState
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

def startWords : Finset Word := {separatorWord false}

inductive State where
  | head
  | bad
  | start (p : Prefix startWords)
  | digits0 (p : Prefix bitWords)
  | digits1 (borrow : Bool) (p : Prefix bitOrZeroSeparator)
  | ending (borrow : Bool) (p : Prefix endWords)
  | done (borrow : Bool)
  deriving DecidableEq, Fintype

def emptyStart : Prefix startWords := ⟨[], by decide⟩

def boolCode (b : Bool) : String := if b then "1" else "0"

def sourceName : State → String
  | .head => "PROBE6.HEAD"
  | .bad => "PROBE6.BAD"
  | .start p => "PROBE6.S.b1.seen0.p" ++ bitsCode p.1
  | .digits0 p => "PROBE6.P.b1.seen0.p" ++ bitsCode p.1
  | .digits1 borrow p =>
      "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1
  | .ending borrow p =>
      "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1
  | .done borrow => "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p"

/-- The source decrements each digit while a borrow is pending. Its separator
and end symbols are copied. -/
def outputSymbol (borrow : Bool) (w : Word) : Word :=
  if isBit w then bitWord (w.getD 4 false != borrow) else w

def symbolStep (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (continueState : Prefix words → State) (finishState : Word → State) :
    Bool × State := Id.run do
  let seen := p.1 ++ [b]
  let candidates := options.filter fun w => seen <+: w
  match candidates.head? with
  | none => return (b, .bad)
  | some w =>
      let written := (output w).getD p.1.length b
      if h : seen ∈ prefixes words then
        return (written, continueState ⟨seen, h⟩)
      else
        return (written, finishState w)

/-- Source-symbol transition of the finite countdown driver. -/
def step : State → Bool → Bool × State
  | .head, true => (true, .start emptyStart)
  | .head, false => (false, .bad)
  | .bad, b => (b, .bad)
  | .done _, b => (b, .bad)
  | .start p, b =>
      symbolStep startWords [separatorWord false] p b id .start
        (fun _ => .digits0 emptyBit)
  | .digits0 p, b =>
      symbolStep bitWords bitOptions p b (outputSymbol true) .digits0
        (fun w => .digits1 (!w.getD 4 false) emptyProbe)
  | .digits1 borrow p, b =>
      symbolStep bitOrZeroSeparator bitOrZeroSeparatorOptions p b
        (outputSymbol borrow) (.digits1 borrow)
        (fun w => if isBit w then .digits1 (borrow && !w.getD 4 false) emptyProbe
          else .ending borrow emptyEnd)
  | .ending borrow p, b =>
      symbolStep endWords [endWord] p b id (.ending borrow) (fun _ => .done borrow)

end Tile.Construction.Prefix.ProbeState



end

-- source: Tile.Construction.Prefix.InventoryRepair
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.InventoryRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

def hasPrefix (p : GluePort String) (pref : String) : Bool :=
  match p with
  | none => false
  | some s => s.startsWith pref

def isTerminalReset (p : GluePort String) : Bool :=
  match p with
  | none => false
  | some s => s.startsWith "c43-r1-reset-start[" && s.endsWith ",terminal]"

/-- The untagged PROBE6 decision fork at the race handoff. -/
def terminalFork (t : PhysicalTile 3 String) : Bool :=
  hasPrefix (t xm) "c43-r1-guide-fork[" && isTerminalReset (t yp)

/-- The v7g race side-zero tag changes only the fork's outward `yp` face. -/
def sideZeroFork (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => if d = yp then (t yp).map (· ++ "#side0") else t d

end Tile.Construction.Prefix.InventoryRepair



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

/-- An explicit finite source-role generator, before six-face deduplication. -/
structure Recipe (Label : Type) where
  RawIndex : Type
  [finite : Fintype RawIndex]
  faces : RawIndex → PhysicalTile 3 Label

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

/-- Physical equality, rather than source occurrence, is the tile identity. -/
def stock : Finset (PhysicalTile 3 Label) := Finset.univ.image R.faces

/-- Canonical physical indices are exactly the generated six-face keys. -/
abbrev Index := {t : PhysicalTile 3 Label // t ∈ R.stock}

instance : Fintype R.Index := Finset.fintypeCoeSort R.stock

def gen (i : R.Index) : PhysicalTile 3 Label := i.1

def family : Tile.Construction.Family.Family Label where
  Index := R.Index
  gen := R.gen

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Prefix.Return
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Return

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

inductive Role where
  | entrance (phase : Fin 35)
  | fork
  | middle (phase : Fin 35)
  | terminal (phase : Fin 36)
  deriving DecidableEq, Fintype

def xm : Direction 3 := ⟨0, .negative⟩

def xp : Direction 3 := ⟨0, .positive⟩

def ym : Direction 3 := ⟨1, .negative⟩

def yp : Direction 3 := ⟨1, .positive⟩

def zm : Direction 3 := ⟨2, .negative⟩

def zp : Direction 3 := ⟨2, .positive⟩

def lab (phase : String) (i : Nat) : String :=
  "c43-r1-Q6SER-periodic-return[" ++ phase ++ "," ++ toString i ++ "]"

inductive Port where
  | entrance (phase : Nat)
  | middle (phase : Nat)
  | terminal (phase : Nat)
  | forkIn
  | continuePort
  | stopPort
  | fromHead
  | toQ0
  deriving DecidableEq

def spell : Port → String
  | .entrance i => lab "entrance" i
  | .middle i => lab "middle" i
  | .terminal i => lab "terminal" i
  | .forkIn => "c43-r1-Q6SER-periodic-return[fork-in]"
  | .continuePort => "c43-r1-Q6SER-periodic-return[continue]"
  | .stopPort => "c43-r1-Q6SER-periodic-return[stop]"
  | .fromHead => "c43-r1-Q6SER-direct-return[from-head]"
  | .toQ0 => "c43-r1-Q6SER-direct-return[to-q0]"

def tile2 (a : Direction 3) (ga : Port) (b : Direction 3) (gb : Port) :
    PhysicalTile 3 Port := fun e =>
  if e = a then some ga else if e = b then some gb else none

def forkTile : PhysicalTile 3 Port := fun e =>
  if e = zm then some .forkIn else
  if e = ym then some .continuePort else
  if e = xm then some .stopPort else none

def entranceTile (i : Fin 35) : PhysicalTile 3 Port :=
  let input := if i.val = 0 then Port.fromHead else Port.entrance i.val
  let output := if i.val = 34 then Port.forkIn else Port.entrance (i.val + 1)
  if i.val = 0 then tile2 zp input xp output else
  if i.val = 32 then tile2 xm input yp output else
  if i.val = 33 then tile2 ym input xp output else
  if i.val = 34 then tile2 xm input zp output else
  tile2 xm input xp output

def middleTile (i : Fin 35) : PhysicalTile 3 Port :=
  let input := if i.val = 0 then Port.continuePort else Port.middle i.val
  let output := if i.val = 34 then Port.forkIn else Port.middle (i.val + 1)
  if i.val = 0 then tile2 yp input zm output else
  if i.val = 1 then tile2 zp input xp output else
  if i.val = 32 then tile2 xm input yp output else
  if i.val = 33 then tile2 ym input xp output else
  if i.val = 34 then tile2 xm input zp output else
  tile2 xm input xp output

def terminalTile (i : Fin 36) : PhysicalTile 3 Port :=
  let input := if i.val = 0 then Port.stopPort else Port.terminal i.val
  let output := Port.terminal (i.val + 1)
  if i.val = 0 then tile2 xp input yp output else
  if i.val = 1 then tile2 ym input zm output else
  if i.val = 2 then tile2 zp input xp output else
  if i.val = 3 then tile2 xm input xp output else
  if i.val = 4 then tile2 xm input ym output else
  if i.val = 22 then tile2 yp input zm output else
  if i.val < 22 then tile2 yp input ym output else
  if i.val = 34 then tile2 zp input xm output else
  if i.val = 35 then tile2 xp input xm .toQ0 else
  tile2 zp input zm output

def entranceOutDir (i : Fin 34) : Direction 3 :=
  if i.val = 32 then yp else xp

def entranceNextInDir (i : Fin 34) : Direction 3 :=
  if i.val = 32 then ym else xm

def middleOutDir (i : Fin 34) : Direction 3 :=
  if i.val = 0 then zm else if i.val = 32 then yp else xp

def middleNextInDir (i : Fin 34) : Direction 3 :=
  if i.val = 0 then zp else if i.val = 32 then ym else xm

def terminalOutDir (i : Fin 35) : Direction 3 :=
  if i.val = 0 then yp else if i.val = 1 then zm else
  if i.val ≤ 3 then xp else if i.val ≤ 21 then ym else
  if i.val ≤ 33 then zm else xm

def terminalNextInDir (i : Fin 35) : Direction 3 :=
  if i.val = 0 then ym else if i.val = 1 then zp else
  if i.val ≤ 3 then xm else if i.val ≤ 21 then yp else
  if i.val ≤ 33 then zp else xp

def typedFaces : Role → PhysicalTile 3 Port
  | .entrance i => entranceTile i
  | .fork => forkTile
  | .middle i => middleTile i
  | .terminal i => terminalTile i

def facesWith (encode : Port → String) (r : Role) : PhysicalTile 3 String :=
  fun e => (typedFaces r e).map encode

/-- The odd source keeps the periodic labels unchanged. -/
def faces (r : Role) : PhysicalTile 3 String := facesWith spell r

/-- The even splice retags every internal periodic label and preserves its
new direct-return seams, as `q6e_stitched_export.py` does. -/
def spellEven : Port → String
  | .fromHead => "c43-r1-Q6SER-direct-return-even[from-head]"
  | .toQ0 => "c43-r1-Q6SER-direct-return-even[to-q0]"
  | p => "c43-r1-Q6RET-even[" ++ spell p ++ "]"

def evenFaces (r : Role) : PhysicalTile 3 String := facesWith spellEven r

def recipe : Recipe String where
  RawIndex := Role
  finite := inferInstance
  faces := faces

def family : Tile.Construction.Family.Family String := recipe.family

end Tile.Construction.Prefix.Return



end


