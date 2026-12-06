-- Prove2me | Definitions.hex_22.hex_76.Def_Tile_Construction_Probe_TailRouteProbeDecoder
-- name    : Tile_Construction_Probe_TailRouteProbeDecoder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T14:48:04.804861+00:00
-- url     : https://prove2.me/theorems/227674f2-51d6-4da6-b83c-0e7dda4a12bb
-- title:
--   Tile.Construction.Probe.TailRouteProbeDecoder
-- statement:
--   The receiver decoder of the typed PROBE station stock (P5T, step 4).
--
--   Definition layer of module `Tile.Construction.Probe.TailRouteProbeDecoder` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailRouteProbeDecoder.lean

import Definitions.hex_3c.hex_ca.Def_Tile_Construction_Prefix_ProbeTailRouteProbeGeomCore
import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

abbrev T3 := PhysicalTile 3 Label

/-- The written bit of a transition label. -/
def wOf (tr : Transition) : Bool := (step tr.current tr.readBit).1

/-- The next state of a transition label. -/
def qOf (tr : Transition) : State := (step tr.current tr.readBit).2

/-- The north run length of a transition label. -/
def kOf (tr : Transition) : ℕ := northRunCount tr.readBit (wOf tr)

/-- A tile with three labelled faces. -/
def tile3 (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (d₃ : Direction 3) (g₃ : Label) : T3 := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else if e = d₃ then some g₃ else none

/-- Run tile `i` of the shifted store (the last one feeds the store bridge). -/
def runNF (tr : Transition) (i : ℕ) : T3 :=
  tile2 ym (.north (.northPath tr i)) yp
    (if i + 1 = kOf tr then .north (.bridge tr 0 false) else .north (.northPath tr (i + 1)))

/-- The store bridge. -/
def bridge0NF (tr : Transition) : T3 :=
  tile2 ym (.north (.bridge tr 0 false)) yp (.north (.bridge tr 0 true))

/-- The first terminal tile, entered from the store bridge. -/
def termNF (tr : Transition) : T3 :=
  if tr.parity then tile2 ym (.north (.bridge tr 0 true)) zm (.north (.oddRepair tr 0))
  else tile2 ym (.north (.bridge tr 0 true)) xp (.north (.evenJog tr 0))

/-- Return tile `i` after the north17 shift. -/
def retNF (tr : Transition) (i : ℕ) : T3 :=
  tile2 (rin tr.parity (wOf tr) i)
    (if i = cDown tr.parity (wOf tr) + 1 then .north (.bridge tr 1 true)
     else .north (.returnPath tr i))
    (rout tr.parity (wOf tr) i)
    (if i = cDown tr.parity (wOf tr) then .north (.bridge tr 1 false)
     else if i + 1 < rlen tr.parity (wOf tr) then .north (.returnPath tr (i + 1))
     else .north (.lo tr.parity (qOf tr) 0))

/-- The returning bridge. -/
def bridge1NF (tr : Transition) : T3 :=
  tile2 yp (.north (.bridge tr 1 false)) ym (.north (.bridge tr 1 true))

/-- The LO-tail tile receiving `lo p q k` (`k < 3`); the last one joins the guide. -/
def loNF (p : Parity) (q : State) (k : ℕ) : T3 :=
  tile2 xm (.north (.lo p q k)) xp
    (if k = 2 ∨ (p = true ∧ k = 0) then .guide p q .entrance else .north (.lo p q (k + 1)))

/-- The decision fork of the station with next state `n`. -/
def forkT (p : Parity) (n : State) : T3 :=
  tile3 xm (.guide p n .fork) zp (.north (.lo p n 3)) yp (.resetStart p (resetKey n))

/-- The odd repair tiles. -/
def repNF (tr : Transition) : ℕ → Option T3
  | 0 => some (tile2 zp (.north (.oddRepair tr 0)) xp (.north (.oddRepair tr 1)))
  | 1 => some (tile2 xm (.north (.oddRepair tr 1)) xp (.north (.oddRepair tr 2)))
  | 2 => some (tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3)))
  | 3 => some (tile2 xm (.north (.oddRepair tr 3)) zm (.north (.oddRepair tr 4)))
  | 4 => some (tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))
  | _ => none

/-- **The receiving tile of a label.** -/
def rcv : Label → Option T3
  | .north (.lo p q k) =>
      if k < 3 then some (loNF p q k) else if k = 3 then some (rawTile p q false .lu) else none
  | .north (.ln p s e) =>
      some (if e.val = 0 then rawTile p s false .ln else rawTile p s false .pb)
  | .north (.bi p s) => some (rawTile p s false .bl)
  | .north (.cp p s) => some (rawTile p s false .en)
  | .north (.branch p s b) => some (rawTile p s b .branch)
  | .north (.q p s b) => some (rawTile p s b .branchBack)
  | .north (.d p s b) => some (rawTile p s b .branchLow)
  | .north (.sa p s b) => some (startTile p s b)
  | .north (.store tr .saSa2) => some (startSecondTile tr.parity tr.current tr.readBit)
  | .north (.store tr .saSb) => some (bridgeStartTile tr.parity tr.current tr.readBit)
  | .north (.store tr .sbSc) => some (northCornerTile tr.parity tr.current tr.readBit)
  | .north (.northPath tr j) => if j < kOf tr then some (runNF tr j) else none
  | .north (.evenJog tr e) =>
      some (if e.val = 0 then tile2 xm (.north (.evenJog tr 0)) xp (.north (.evenJog tr 1))
        else tile2 xm (.north (.evenJog tr 1)) zm (.north (.evenDrop tr 0)))
  | .north (.evenDrop tr e) =>
      some (if e.val = 0 then tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1))
        else tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))
  | .north (.oddRepair tr j) => repNF tr j
  | .north (.returnPath tr j) =>
      if j < rlen tr.parity (wOf tr) then some (retNF tr j) else none
  | .north (.bridge tr n o) =>
      some (if n.val = 0 then (if o then termNF tr else bridge0NF tr)
        else (if o then retNF tr (cDown tr.parity (wOf tr) + 1) else bridge1NF tr))
  | .guide p n .entrance => some (guideTile p n 0)
  | .guide p n (.edge j) => some (guideTile p n ⟨j.val + 1, by omega⟩)
  | .guide p n .fork => some (forkT p n)
  | .resetStart _ _ => none

/-- **The face on which a label is received.** -/
def rface : Label → Direction 3
  | .north (.lo _ _ k) => if k = 3 then zm else xm
  | .north (.ln _ _ _) => xm
  | .north (.bi _ _) => zp
  | .north (.cp _ _) => xm
  | .north (.branch _ _ b) => if b then ym else yp
  | .north (.q _ _ _) => xp
  | .north (.d _ _ b) => if b then ym else yp
  | .north (.sa _ _ _) => xp
  | .north (.store _ .saSa2) => xp
  | .north (.store _ _) => zm
  | .north (.northPath _ _) => ym
  | .north (.evenJog _ _) => xm
  | .north (.evenDrop _ _) => zp
  | .north (.oddRepair _ j) => if j = 0 ∨ j = 4 then zp else xm
  | .north (.returnPath tr j) => rin tr.parity (wOf tr) j
  | .north (.bridge _ n _) => if n.val = 0 then ym else yp
  | .guide _ _ (.edge j) => gin ⟨j.val + 1, by omega⟩
  | .guide _ _ _ => xm
  | .resetStart _ _ => zm

/-- **The PROBE station decoder.** -/
def D (f : Direction 3) (l : Label) : Option T3 := if f = rface l then rcv l else none

/-- A tile is decoded consistently on all its faces. -/
def Spec (x : T3) : Prop := ∀ f l, x f = some l → D f l = none ∨ D f l = some x

section Reader

variable (p : Parity) (s : State) (b : Bool)

end Reader

theorem pos_eq_iff (a b c a' b' c' : ℤ) : pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem start_lt (b w : Bool) : sourceStartY b + 1 < sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem run_count (b w : Bool) :
    sourceStartY b + (northRunCount b w : ℤ) = sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

/-- Off the two cells next to the store bridge, the north17 shift keeps a store tile. -/
theorem shifted_eq_self (p : Parity) (s : State) (b : Bool) (q : Position 3) (t : T3)
    (h1 : q ≠ pos (storeX p) (sourceStoreY (step s b).1 - 1) 2)
    (h2 : q ≠ pos (storeX p) (sourceStoreY (step s b).1) 2) :
    shiftedStoreTile p s b q t = t := by
  funext e
  simp [shiftedStoreTile, h1, h2]

section Store

variable (p : Parity) (s : State) (b : Bool)

/-- **Normal form of a shifted run tile.** -/
theorem run_eq (i : Fin (northRunCount b (step s b).1)) :
    shiftedStoreTile p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : ℤ)) 2) (northRunTile p s b i) =
      runNF (transition p s b) i.val := by
  have hk := run_count b (step s b).1
  have hi := i.isLt
  funext e
  simp only [shiftedStoreTile, runNF, northRunTile, tile2, pos_eq_iff, kOf, wOf, transition]
  by_cases hl : i.val + 1 = northRunCount b (step s b).1
  · have h1 : sourceStartY b + 1 + (i.val : ℤ) = sourceStoreY (step s b).1 - 1 := by
      have : ((i.val + 1 : ℕ) : ℤ) = (northRunCount b (step s b).1 : ℤ) := by rw [hl]
      push_cast at this
      omega
    simp only [h1, true_and, and_self, hl, ↓reduceIte]
    by_cases he : e = yp
    · subst he; simp [show (yp : Direction 3) ≠ ym by decide]
    · simp [he]
  · have h1 : ¬ (sourceStartY b + 1 + (i.val : ℤ) = sourceStoreY (step s b).1 - 1) := by
      intro h
      apply hl
      have : (i.val : ℤ) + 1 = (northRunCount b (step s b).1 : ℤ) := by omega
      exact_mod_cast this
    have h2 : ¬ (sourceStartY b + 1 + (i.val : ℤ) = sourceStoreY (step s b).1) := by
      have : (i.val : ℤ) < northRunCount b (step s b).1 := by exact_mod_cast hi
      omega
    simp [h1, h2, hl]

/-- The first terminal tile after the north17 shift. -/
theorem term_first_eq (d : Direction 3) (g : Label) (x : ℤ) (hx : storeX p = x) :
    shiftedStoreTile p s b (pos x (sourceStoreY (step s b).1) 2)
      (tile2 ym (.north (.northPath (transition p s b)
        (northRunCount b (step s b).1))) d g) =
      tile2 ym (.north (.bridge (transition p s b) 0 true)) d g := by
  subst hx
  funext e
  simp only [shiftedStoreTile, tile2, pos_eq_iff]
  have : ¬ sourceStoreY (step s b).1 = sourceStoreY (step s b).1 - 1 := by omega
  by_cases he : e = ym
  · subst he; simp [this]
  · simp [this, he]

end Store

section Return

variable (p : Parity) (s : State) (b : Bool)

/-- The return normal form at a station, with its parity and written bit. -/
theorem retNF_tr (i : ℕ) : retNF (transition p s b) i =
    tile2 (rin p (step s b).1 i)
      (if i = cDown p (step s b).1 + 1 then .north (.bridge (transition p s b) 1 true)
       else .north (.returnPath (transition p s b) i))
      (rout p (step s b).1 i)
      (if i = cDown p (step s b).1 then .north (.bridge (transition p s b) 1 false)
       else if i + 1 < rlen p (step s b).1 then .north (.returnPath (transition p s b) (i + 1))
       else .north (.lo p (step s b).2 0)) := rfl

theorem toward_rin (w : Bool) (i : ℕ) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward (rpt p w i) (rprev p w i) = rin p w i := rfl

theorem toward_rout (w : Bool) (i : ℕ) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward (rpt p w i) (rnext p w i) = rout p w i := rfl

omit p s b in
/-- The face bookkeeping of a shifted return tile, on abstract faces and labels. -/
theorem ret_ite {α : Type} (e rI rO : Direction 3) (dC dI : Prop) [Decidable dC] [Decidable dI]
    (hio : rI ≠ rO) (hC : dC → rO = ym) (hI : dI → rI = yp) (hCI : ¬ (dC ∧ dI))
    (A B X Y : α) :
    (if dC ∧ e = ym then some A else if dI ∧ e = yp then some B
      else if e = rI then some X else if e = rO then some Y else none) =
    (if e = rI then some (if dI then B else X)
      else if e = rO then some (if dC then A else Y) else none) := by
  have hyy : (ym : Direction 3) ≠ yp := by decide
  by_cases hc : dC <;> by_cases hi : dI <;> by_cases h1 : e = rI <;> by_cases h2 : e = rO <;>
    simp_all

/-- **Normal form of a shifted return tile.** -/
theorem ret_eq (i : Fin (returnPoints p (step s b).1).length) :
    shiftedReturnTile p s b i = retNF (transition p s b) i.val := by
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  have hio := ret_in_ne_out p (step s b).1 i.val hlt
  rw [retNF_tr]
  funext e
  simp only [shiftedReturnTile, returnTile, tile2, crossesDown_iff, crossesIn_iff,
    rpt_eq, rprev_eq, rnext_eq, toward_rin, toward_rout, decide_eq_true_eq]
  have hrl : (returnPoints p (step s b).1).length = rlen p (step s b).1 := rfl
  simp only [hrl]
  apply ret_ite e _ _ _ _ hio
  · intro h
    rw [h]
    exact rout_cDown p _
  · intro h
    rw [h]
    exact rin_cIn p _
  · omega

end Return

section Station

variable (p : Parity) (s : State) (b : Bool)

theorem store_y_gt (w : Bool) : 1 < sourceStoreY w := by cases w <;> decide

theorem northShift_low (y x y' z : ℤ) (h : y' < y) : northShift y (pos x y' z) = pos x y' z := by
  have : ¬ y ≤ y' := by omega
  simp [northShift, pos, this]

end Station

end Tile.Construction.Probe.TailRouteProbeDecoder


