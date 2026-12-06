-- Prove2me | Definitions.hex_de.hex_08.Def_SscTrack
-- name    : SscTrack
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.304609+00:00
-- url     : https://prove2.me/theorems/de08811a-e9ed-5f4e-8113-0f7671b17bda
-- title:
--   Alternating work and caller tracks on TM0
-- statement:
--   A finite-state simulator uses alternate cells of the four-symbol work tape, while preserving caller data at every interleaved address.

import Definitions.hex_a1.hex_8b.Def_SscTapeInterval

namespace Ssc

abbrev trackStates (q : ℕ) := q+(q+1)+(q+1)

def trackLive {q : ℕ} (s : Fin (q+1)) : Fin (trackStates q+1) :=
  ⟨s.val,by have := s.isLt; unfold trackStates; omega⟩

def trackLeft {q : ℕ} (s : Fin (q+1)) : Fin (trackStates q+1) :=
  ⟨q+1+s.val,by have := s.isLt; unfold trackStates; omega⟩

def trackRight {q : ℕ} (s : Fin (q+1)) : Fin (trackStates q+1) :=
  ⟨2*(q+1)+s.val,by have := s.isLt; unfold trackStates; omega⟩

/-- Simulate a one-tape machine on every other cell. A write takes one real transition.
Moves take two transitions; the first stores the destination control and the direction. -/
def trackMachine {q : ℕ} (M : Machine q) : Machine (trackStates q) := fun s x =>
  if live : s.val<q+1 then
    (M ⟨s.val,live⟩ x).map (fun (j,a) => match a with
      | .write y => (trackLive j,.write y)
      | .move .left => (trackLeft j,.move .left)
      | .move .right => (trackRight j,.move .right))
  else if left : s.val<2*(q+1) then
    some (trackLive ⟨s.val-(q+1),by omega⟩,.move .left)
  else
    some (trackLive ⟨s.val-2*(q+1),by have := s.isLt; unfold trackStates at this; omega⟩,.move .right)

@[simp] theorem track_live {q : ℕ} (M : Machine q) (s : Fin (q+1)) (x : Symbol) :
    trackMachine M (trackLive s) x = (M s x).map (fun (j,a) => match a with
      | .write y => (trackLive j,.write y)
      | .move .left => (trackLeft j,.move .left)
      | .move .right => (trackRight j,.move .right)) := by
  simp [trackMachine,trackLive,s.isLt]

@[simp] theorem track_left {q : ℕ} (M : Machine q) (s : Fin (q+1)) (x : Symbol) :
    trackMachine M (trackLeft s) x=some (trackLive s,.move .left) := by
  have less : q+1+s.val<2*(q+1) := by have := s.isLt; omega
  simp [trackMachine,trackLeft,less,show ¬q+1+s.val<q+1 by omega]

@[simp] theorem track_right {q : ℕ} (M : Machine q) (s : Fin (q+1)) (x : Symbol) :
    trackMachine M (trackRight s) x=some (trackLive s,.move .right) := by
  simp [trackMachine,trackRight,show ¬2*(q+1)+s.val<q+1 by omega,show ¬2*(q+1)+s.val<2*(q+1) by omega]

/-- Agreement with the simulated work tape on the relevant interval. The other track
can contain any symbols chosen by the caller. -/
def OnTrack {q : ℕ} (base lo hi : ℤ) (x : Cfg q × ℤ) (w : Cfg (trackStates q) × ℤ) : Prop :=
  w.1.q=trackLive x.1.q ∧ w.2=base+2*x.2 ∧
  ∀ j, lo≤j → j≤hi → cell w (base+2*j)=cell x j

def trackOutputAt {q : ℕ} (c : Cfg q) (bits : List Bool) : Prop :=
  (∀ i : Fin bits.length, c.Tape.nth (2*(i.val:ℤ))=bitSymbol bits[i]) ∧
  c.Tape.nth (2*(bits.length:ℤ))=Symbol.sep
where
  bitSymbol (b : Bool) : Symbol := if b then .one else .zero

end Ssc


