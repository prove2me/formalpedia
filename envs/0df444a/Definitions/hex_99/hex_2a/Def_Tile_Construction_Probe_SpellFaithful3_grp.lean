-- Prove2me | Definitions.hex_99.hex_2a.Def_Tile_Construction_Probe_SpellFaithful3_grp
-- name    : Tile_Construction_Probe_SpellFaithful3_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:18:33.96269+00:00
-- url     : https://prove2.me/theorems/992aaff7-99ba-44cf-bfe5-247dfff477f0
-- title:
--   Probe.SpellFaithful3 and 12 more modules
-- statement:
--   Definition layer of 13 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Probe.NorthBase`, `Tile.Construction.Probe.GuideProducer`, `Tile.Construction.Probe.ScheduleIdxKeys`, `Tile.Construction.Probe.StationChain`, `Tile.Construction.Probe.Terminal`, `Tile.Construction.Probe.ResetBoxes`, `Tile.Construction.Probe.TailSpellReflectReset`, `Tile.Construction.Probe.TailProbeUnionGrammar`, `Tile.Construction.Probe.TailRouteReset`, `Tile.Construction.Probe.Lu`, `Tile.Construction.Probe.ResetFaces`, `Tile.Construction.Probe.FramedStationGuide`, `Tile.Construction.Probe.SpellFaithful3`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/NorthBase.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/GuideProducer.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ScheduleIdxKeys.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/StationChain.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Terminal.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ResetBoxes.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailSpellReflectReset.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailProbeUnionGrammar.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailRouteReset.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Lu.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ResetFaces.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/FramedStationGuide.lean and 1 more modules

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp
import Definitions.hex_c8.hex_a6.Def_Tile_Construction_Passes_Tdn_StructJ
import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp

-- source: Tile.Construction.Probe.NorthBase
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- These four literal heads classify the actual three-constructor Label type. -/
inductive SpellingHead where
  | north | guide | reset | edge

def SpellingHead.text : SpellingHead → String
  | .north => "c43-r1-n"
  | .guide => "c43-r1-g"
  | .reset => "c43-r1-r"
  | .edge => "c43-r1-e"

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Probe.GuideProducer
section

set_option autoImplicit false

namespace Tile.Construction.Probe.GuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Word

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Hits

/-- The guide cell `(31, 8, 6)` of a PROBE6 station at the zero origin. -/
def guideCell : Position 3 := pos 31 8 6

end Tile.Construction.Probe.GuideProducer



end

-- source: Tile.Construction.Probe.ScheduleIdxKeys
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.Geometry Tile.Construction.Prefix.Q6serGen

abbrev Key := ℤ × ℤ × ℤ

def keyPos (p : Position 3) : Key := (p 0, p 1, p 2)

/-- The station geometries with coordinates decoded to keys. -/
def pgeomK (g : Nat) : List Key := (pgeom g).map keyPos

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Probe.StationChain
section

set_option autoImplicit false

namespace Tile.Construction.Probe.StationChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunCount sourceStartY sourceStoreY storeX)

open Tile.Construction.Prefix.ProbeStationShift (storeBridge returnBridge)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing thisPoint)

open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece)

abbrev TMove := Position 3 × PhysicalTile 3 Label

/-- A shared label other than the terminal reset key. -/
def NonTerm (l : Label) : Prop := ∀ q, l ≠ .resetStart q .terminalKey

/-- `c` is adjacent to `a` through the face `o` of `a`, with one label on the two
facing faces. -/
def FLink (a c : TMove) : Prop :=
  ∃ o : Direction 3, nbr a.1 o = c.1 ∧
    ∃ l : Label, a.2 o = some l ∧ c.2 o.opposite = some l ∧ NonTerm l

section Station

variable (p : Parity) (s : State) (b : Bool)

end Station

end Tile.Construction.Probe.StationChain



end

-- source: Tile.Construction.Probe.Terminal
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (seamLabel outputDir)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

/-- The terminal seam spelling of side `s`. -/
abbrev X (s : Fin 4) (p : Bool) : String := Tile.Construction.Race.Race55Source.spell
    (s, .resetTerminal p)

end Tile.Construction.Probe.Terminal



end

-- source: Tile.Construction.Probe.ResetBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetBoxes

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

def tailBoxes : List Box :=
  (cornerBoxes Tile.Construction.Prefix.Stitch.tailCorners).map (fun s => shiftBox s (31, 0, 0)) ++
    [segBox (31, 8, 5) (31, 8, 5)]

def lowerBoxes (s : Bool) : List Box :=
  (cornerBoxes (if s then Tile.Construction.Prefix.Stitch.lowerFirstCorners
    else Tile.Construction.Prefix.Stitch.lowerMiddleCorners)).map fun b => shiftBox b (31, 0, 0)

/-- The west chain `x ∈ [0, 29]` at `y = 8`, `z = 5`. -/
def westBox : Box := ((0, 8, 5), (29, 8, 5))

/-- The boxes of a column piece: lower path, west chain, middle fork. -/
def colBoxes (s : Bool) : List Box := lowerBoxes s ++ [westBox] ++ [segBox (-1, 8, 5) (-1, 8, 5)]

def headBoxes : List Box :=
  (cornerBoxes Tile.Construction.Prefix.Stitch.headCorners).map fun b => shiftBox b (-1, 0, 0)

end Tile.Construction.Probe.ResetBoxes



end

-- source: Tile.Construction.Probe.TailSpellReflectReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSpellReflectReset

open Tile.Construction.Prefix.ProbeResetLN

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Family.OwnedSpellInjFields (nth)

/-- Character grammar of the original reset phase stems. -/
def phaseChars (p : Bool) : Phase → List Char
  | .tail => ['t', 'a', 'i', 'l', ','] ++ parityChars p
  | .lowerFirst => ['l', 'o', 'w', 'e', 'r', ','] ++ parityChars p ++ [',', 'f', 'i', 'r', 's', 't']
  | .lowerMiddle => ['l', 'o', 'w', 'e', 'r', ','] ++ parityChars p ++ [',', 'm', 'i', 'd', 'd', 'l', 'e']
  | .west => ['w', 'e', 's', 't', ','] ++ parityChars p
  | .head => ['h', 'e', 'a', 'd', ','] ++ parityChars p
  | .bridge => ['b', 'r', 'i', 'd', 'g', 'e', ','] ++ parityChars p

/-- Character grammar of the retained reset ports, including the opposite-parity launch. -/
def portChars : Port → List Char
  | .edge p ph i => ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '['] ++ phaseChars p ph ++ [','] ++
      natChars i ++ [']']
  | .continueIn p => ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [',', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ']']
  | .terminalIn p => ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [',', 't', 'e', 'r', 'm', 'i', 'n', 'a', 'l', ']']
  | .tailFork p => ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i', 'l', '-', 'f', 'o', 'r', 'k', '['] ++ parityChars p ++ [']']
  | .lower p first => ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w', 'e', 'r', '['] ++ parityChars p ++ [','] ++
      (if first then ['f', 'i', 'r', 's', 't', ']'] else ['m', 'i', 'd', 'd', 'l', 'e', ']'])
  | .westIn p => ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's', 't', '-', 'i', 'n', '['] ++ parityChars p ++ [']']
  | .arrive p => ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r', 'i', 'v', 'e', '['] ++ parityChars p ++ [']']
  | .upper p => ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p', 'e', 'r', '['] ++ parityChars p ++ [']']
  | .launch p => labelChars (.north (.lo (!p) .head 3))
  | .r2 => ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']']

/-- The phase letter, and first/middle letter for lower paths, identify the phase. -/
def phaseKey (l : List Char) : Nat :=
  if nth l 0 = 't' then 0
  else if nth l 0 = 'l' then (if nth l 8 = 'f' then 1 else 2)
  else if nth l 0 = 'w' then 3
  else if nth l 0 = 'h' then 4
  else 5

def phaseIdx : Phase → Nat
  | .tail => 0 | .lowerFirst => 1 | .lowerMiddle => 2
  | .west => 3 | .head => 4 | .bridge => 5

/-- Fixed head characters determine the reset-port constructor. -/
def portKey (l : List Char) : Nat :=
  if nth l 7 = 'e' then 0
  else if nth l 7 = 'n' then 8
  else if nth l 8 = '2' then 9
  else if nth l 13 = 's' then (if nth l 21 = 'c' then 1 else 2)
  else if nth l 13 = 't' then 3
  else if nth l 13 = 'l' then 4
  else if nth l 13 = 'w' then 5
  else if nth l 13 = 'a' then 6
  else 7

def portIdx : Port → Nat
  | .edge _ _ _ => 0 | .continueIn _ => 1 | .terminalIn _ => 2
  | .tailFork _ => 3 | .lower _ _ => 4 | .westIn _ => 5
  | .arrive _ => 6 | .upper _ => 7 | .launch _ => 8 | .r2 => 9

end Tile.Construction.Probe.TailSpellReflectReset



end

-- source: Tile.Construction.Probe.TailProbeUnionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailProbeUnionGrammar

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeResetLN (Port)

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Probe.TailSpellReflectReset (portChars)

open Tile.Construction.Family.OwnedSpellInjFields (nth)

/-- Joint head classes: north, guide, reset-start, and private reset-only heads. -/
def jointKey (l : List Char) : Nat :=
  if nth l 7 = 'n' then 0
  else if nth l 7 = 'g' then 1
  else if nth l 7 = 'e' then (if nth l 12 = 'g' then 1 else 3)
  else if nth l 13 = 's' then 2
  else 3

def probeClass : Label → Nat
  | .north _ => 0 | .guide _ _ _ => 1 | .resetStart _ _ => 2

def resetClass : Port → Nat
  | .launch _ => 0 | .continueIn _ | .terminalIn _ => 2 | _ => 3

end Tile.Construction.Probe.TailProbeUnionGrammar



end

-- source: Tile.Construction.Probe.TailRouteReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort finalPort finalDirection serialTile forkTile Role typedFaces)

/-- The point before index `i` of a phase (its producer at index `0`). -/
def prevPt (ph : Phase) (i : Fin (points ph).length) : Pt :=
  if h : i.val = 0 then producer ph else (points ph)[i.val - 1]'(by omega)

/-- The output face of a serial tile. -/
def outFace (ph : Phase) (i : Fin (points ph).length) : Direction 3 :=
  if h : i.val + 1 < (points ph).length then toward (points ph)[i.val] (points ph)[i.val + 1]
  else finalDirection ph

/-- The output port of a serial tile. -/
def outPort (q : Bool) (ph : Phase) (i : Fin (points ph).length) : Port :=
  if i.val + 1 < (points ph).length then .edge q ph i.val else finalPort q ph

/-- The input face of a serial tile. -/
def inFace (ph : Phase) (i : Fin (points ph).length) : Direction 3 :=
  toward (points ph)[i.val] (prevPt ph i)

/-- The input port of a serial tile. -/
def inPort (q : Bool) (ph : Phase) (i : Fin (points ph).length) : Port :=
  if i.val = 0 then firstPort q ph else .edge q ph (i.val - 1)

/-- Boolean unit-step chain check of a point list. -/
def unitChain : List Pt → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (UnitStep a b) && unitChain (b :: rest)

theorem phase_length_pos (ph : Phase) : 0 < (points ph).length := by
  cases ph <;> decide

/-- The typed reset stock. -/
def stockT : Finset (PhysicalTile 3 Port) := Finset.univ.image typedFaces

/-- The first tile of a phase. -/
def firstTile (q : Bool) (ph : Phase) : PhysicalTile 3 Port :=
  serialTile q ph ⟨0, phase_length_pos ph⟩

/-- The receiving tile of a port, read off the port. -/
def candR : Port → Option (PhysicalTile 3 Port)
  | .edge q ph i =>
      if h : i + 1 < (points ph).length then some (serialTile q ph ⟨i + 1, h⟩) else none
  | .continueIn q => some (firstTile q .tail)
  | .terminalIn q => some (firstTile q .bridge)
  | .lower q first => some (firstTile q (if first then .lowerFirst else .lowerMiddle))
  | .westIn q => some (firstTile q .west)
  | .upper q => some (firstTile q .head)
  | .tailFork q => some (forkTile q true)
  | .arrive q => some (forkTile q false)
  | .launch _ => none
  | .r2 => none

/-- **The reset receiver decoder**: the candidate, if it carries the port on the face. -/
def DR (f : Direction 3) (l : Port) : Option (PhysicalTile 3 Port) :=
  match candR l with
  | some c => if c f = some l then some c else none
  | none => none

/-- The move of index `i` of a phase translated by `v`. -/
def phaseMove (q : Bool) (ph : Phase) (v : Position 3) (i : Fin (points ph).length) :
    PhysicalMove 3 Port :=
  (Position.translate v (cp (points ph)[i.val]), serialTile q ph i)

variable (S : System 3 Port) (hstock : S.tileSet = stockT) (hstr : ∀ l, 0 < S.glue.strength l)

include hstock hstr

end Tile.Construction.Probe.TailRouteReset



end

-- source: Tile.Construction.Probe.Lu
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Lu

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

noncomputable section

/-- Only the generation-parity conventions are converted. -/
def sourceParity : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

/-- The existing ordinary source LU, with its unchanged String spelling. -/
def sourceLu (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (b : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Prefix.ProbeReader.physicalSpell
    (Tile.Construction.Prefix.ProbeReader.rawTile p s b .lu)

/-- Index zero is the actual reader-prefix head, not a stock-row number. -/
def luIndex (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (b : Bool) : Tile.Construction.Prefix.ProbeFamily.StationIndex :=
  ⟨(p, s, b), ⟨0, by
    simp only [Tile.Construction.Prefix.ProbeStation.stationPiece,
      Tile.Construction.Prefix.ProbeStation.nativePiece,
      Tile.Construction.Prefix.ProbeReader.readerPiece,
      List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    omega⟩⟩

end

end Tile.Construction.Probe.Lu



end

-- source: Tile.Construction.Probe.ResetFaces
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Probe.TailRouteReset (outFace outPort inFace inPort)

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort finalPort finalDirection serialTile forkTile Role typedFaces)

/-- **The designated input face** of a reset role. -/
def rIn : Role → Direction 3
  | .serial _ ph i => inFace ph i
  | .fork _ _ => xp
  | .guard => zm

/-- **The face on which a port is sent.** -/
def sendFace : Port → Direction 3
  | .edge _ ph i =>
      if h : i + 1 < (points ph).length then toward ((points ph)[i]'(by omega)) (points ph)[i + 1]
      else zm
  | .continueIn _ => yp
  | .terminalIn _ => yp
  | .tailFork _ => xm
  | .westIn _ => xm
  | .arrive _ => xm
  | .lower _ _ => zm
  | .upper _ => zp
  | .launch _ => zp
  | .r2 => yp

end Tile.Construction.Probe.ResetFaces



end

-- source: Tile.Construction.Probe.FramedStationGuide
section

set_option autoImplicit false

namespace Tile.Construction.Probe.P5FramedStationGuide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.FrameZero.ProbeSemantics

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- A legal strict prefix of END with borrow=true. This is a semantic stock
witness, not a claim that a seed-fed execution reaches the state. -/
def terminalPredecessor : State :=
  .ending true ⟨Tile.Construction.Prefix.State.endWord.take 5, by decide⟩

def terminalIndex (p : Bool) : Tile.Construction.Prefix.ProbeFamily.StationIndex :=
  ⟨(p, terminalPredecessor, false), finalForkIndex p terminalPredecessor false⟩

end Tile.Construction.Probe.P5FramedStationGuide



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

/-- The canonical TDN station labels (the image of `tag` on the station alphabet). -/
def CanonN : GLab → Bool
  | .rdr _ _ (.lo nxt _) => !nxt
  | .rdr _ _ (.guide _) => true
  | .rdr _ _ .reset => true
  | .rdr _ _ l => isCur l
  | .prv _ _ _ (.shear l _) => privBase l
  | .prv _ _ _ l => privBase l

/-- Not a shear label. -/
def NSN : GLab → Bool
  | .prv _ _ _ (.shear _ _) => false
  | _ => true

/-- The literal heads of the TDN station spellings, indexed by `codeG`. -/
def tagsN : List (List Char) :=
  ["c43-r1-north[north17[base,lo[".toList, "c43-r1-north[north17[base,ln[".toList,
   "c43-r1-north[north17[base,bi[".toList, "c43-r1-north[north17[base,cp[".toList,
   "c43-r1-north[north17[base,branch[".toList, "c43-r1-north[north17[base,q[".toList,
   "c43-r1-north[north17[base,d[".toList, "c43-r1-north[north17[base,sa[".toList,
   "c43-r1-north[north17[base,store[".toList, "c43-r1-north[north17[base,np[".toList,
   "c43-r1-north[north17[base,even-jog[".toList, "c43-r1-north[north17[base,even-drop[".toList,
   "c43-r1-north[north17[base,odd-repair[".toList, "c43-r1-north[north17[base,return[".toList,
   "c43-r1-north[north17[bridge,".toList, "c43-r1-guide-in[".toList, "c43-r1-edge[guide,".toList,
   "c43-r1-guide-fork[".toList, "c43-r1-reset-start[".toList, "c43-r1-shear[tdn,".toList,
   "<missing-crossing>".toList]

/-- The constructor code of a local label (its index in `tagsN`). -/
def codeL : LL → ℕ
  | .lo _ _ => 0
  | .ln _ => 1
  | .bi => 2
  | .cp => 3
  | .branch _ => 4
  | .q _ => 5
  | .d _ => 6
  | .sa _ => 7
  | .store _ => 8
  | .northPath _ => 9
  | .evenJog _ => 10
  | .evenDrop _ => 11
  | .oddRepair _ => 12
  | .returnPath _ => 13
  | .bridge _ _ => 14
  | .guide .entrance => 15
  | .guide (.edge _) => 16
  | .guide .fork => 17
  | .reset => 18
  | .shear _ _ => 19
  | .missing => 20

/-- The constructor code of a station label (the code of its local label). -/
def codeG : GLab → ℕ
  | .rdr _ _ l => codeL l
  | .prv _ _ _ l => codeL l

/-- The canonical non-shear station labels of each code (the shapes that `CanonN` and `NSN`
leave; the codes of `shear`, `missing` and of the non-canonical labels do not occur). -/
def Shp : ℕ → GLab → Prop
  | 0, a => ∃ j p n, a = .rdr j p (.lo false n)
  | 1, a => ∃ j p e, a = .rdr j p (.ln e)
  | 2, a => ∃ j p, a = .rdr j p .bi
  | 3, a => ∃ j p, a = .rdr j p .cp
  | 4, a => ∃ j p v, a = .rdr j p (.branch v)
  | 5, a => ∃ j p v, a = .rdr j p (.q v)
  | 6, a => ∃ j p v, a = .rdr j p (.d v)
  | 7, a => ∃ j p v, a = .rdr j p (.sa v)
  | 8, a => ∃ j p b e, a = .prv j p b (.store e)
  | 9, a => ∃ j p b k, a = .prv j p b (.northPath k)
  | 10, a => ∃ j p b e, a = .prv j p b (.evenJog e)
  | 11, a => ∃ j p b e, a = .prv j p b (.evenDrop e)
  | 12, a => ∃ j p b k, a = .prv j p b (.oddRepair k)
  | 13, a => ∃ j p b k, a = .prv j p b (.returnPath k)
  | 14, a => ∃ j p b k o, a = .prv j p b (.bridge k o)
  | 15, a => ∃ j p, a = .rdr j p (.guide .entrance)
  | 16, a => ∃ j p i, a = .rdr j p (.guide (.edge i))
  | 17, a => ∃ j p, a = .rdr j p (.guide .fork)
  | 18, a => ∃ j p, a = .rdr j p .reset
  | _, _ => True

/-- The TDN station alphabet: no `missing`, shears only of private labels. -/
def okN : LL → Bool
  | .missing => false
  | .shear l _ => privBase l
  | _ => true

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

/-- The literal heads of the TDN route spellings of **every** label, indexed by `codeT`
(`Tile.Construction.Passes.Delay.SpellFaithful2.codeT`): the launch head is refined to the `lo`
station head `"c43-r1-north[north17[base,lo["`, the shear head to `"c43-r1-shear[tdn,"`, and the
placeholder `"<missing-crossing>"` is the thirteenth. -/
def tagsR : List (List Char) :=
  ["c43-r1-reset-start[".toList, "c43-r1-edge[tail,".toList, "c43-r1-reset-tail-fork[".toList,
   "c43-r1-reset-lower[".toList, "c43-r1-edge[lower,".toList, "c43-r1-reset-west-in[".toList,
   "c43-r1-edge[west,".toList, "c43-r1-reset-arrive[".toList, "c43-r1-reset-upper[".toList,
   "c43-r1-edge[head,".toList, "c43-r1-north[north17[base,lo[".toList, "c43-r1-shear[tdn,".toList,
   "<missing-crossing>".toList]

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end


