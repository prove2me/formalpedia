-- Prove2me | Definitions.hex_45.hex_4f.Def_SscPacketWeights
-- name    : SscPacketWeights
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:14:03.768247+00:00
-- url     : https://prove2.me/theorems/454f1ab8-d047-5250-88da-2b59d2d9e303
-- title:
--   Packet matrix and crossing entries
-- statement:
--   Compute the full matrix entry or row coefficient for supplied parent port and tile indices.

import Definitions.hex_4e.hex_68.Def_SscGridWeightMachine
import Definitions.hex_34.hex_41.Def_SscCrossingMachine
import Definitions.hex_c9.hex_18.Def_SscLayoutView

namespace Ssc.D1.PacketWeights

open WordCode WordCode.WordFunction

def weight (w : List Bool) (p ell : ℕ) (z : List Bool) (N c h r : ℕ) :=
  GridSample.horner (GridWeightMachine.arguments (![w,natWord p,natWord ell,z,natWord N,natWord c,natWord h,natWord r] : Store 8))

def zeros (w : List Bool) (p ell : ℕ) := WordChunk.padded (GridSample.blockSize w p ell) []

variable {n : ℕ} {w raw z : Store n→List Bool} {p ell N c h r a i x y half tile tier key : Store n→ℕ}

noncomputable def evaluate (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell) (Z : Routine z)
    (D : Number N) (C : Number c) (H : Number h) (R : Number r) : Routine (fun s=>weight (w s) (p s) (ell s) (z s) (N s) (c s) (h s) (r s)) := by
  let fields (s : Store n) : Store 8 := ![w s,natWord (p s),natWord (ell s),z s,natWord (N s),natWord (c s),natWord (h s),natWord (r s)]
  let build : ∀j : Fin 8,Routine (fun s=>fields s j) :=
    Fin.cases W (Fin.cases P (Fin.cases E (Fin.cases Z (Fin.cases D (Fin.cases C (Fin.cases H (Fin.cases R (fun i=>Fin.elim0 i))))))))
  exact compose (f:=fun t : Store 8=>GridSample.horner (GridWeightMachine.arguments t)) (g:=fun j s=>fields s j) (GridWeightMachine.program sound) build

def zeroWord (W : Routine w) (P : Number p) (E : Number ell) : Routine (fun s=>zeros (w s) (p s) (ell s)) :=
  BinaryMagnitude.pad (literal []) (times E (times (size W) P))

def matrix (w : List Bool) (p ell half h : ℕ) (z raw : List Bool) (e j : ℕ) :=
  if LayoutView.keyAt raw e=LayoutView.keyAt raw j then
    weight w p ell z (2*half) half h ((half+LayoutView.slotAt raw j-LayoutView.slotAt raw e)%(2*half))
  else zeros w p ell

noncomputable def matrixEntry (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell) (L : Number half)
    (H : Number h) (Z : Routine z) (R : Routine raw) (X : Number x) (Y : Number y) :
    Routine (fun s=>matrix (w s) (p s) (ell s) (half s) (h s) (z s) (raw s) (x s) (y s)) := by
  let d := times (constant 2) L
  let slot := GridConstruction.difference (plus L (LayoutView.slot R Y)) (LayoutView.slot R X)
  let val := evaluate sound W P E Z d L H (remainder slot d)
  apply (whenTrue (eqTest (LayoutView.key R X) (LayoutView.key R Y)) val (zeroWord W P E)).convert
  intro s; simp [matrix]

def offset (half h row tile : ℕ) : ℤ :=
  (↑(((half+h)%(2*half))+row):ℤ)-↑(half+tile)

def gate (raw : List Bool) (a i e key tile : ℕ) :=
  let side := LayoutView.wireGroup false raw a i e
  let dst := TileCoordinates.sides key tile a i
  decide (LayoutView.keyAt raw e=key ∧ side=dst.1 ∧ side≠dst.2)

def crossing (w : List Bool) (p ell half a i h : ℕ) (z raw : List Bool) (e key tile b : ℕ) :=
  if gate raw a i e key tile then
    let diagonal := weight w p ell z (2*half) half h ((half+h)%(2*half))
    CrossingMachine.value w p ell a i b (offset half h (LayoutView.slotAt raw e) tile) z diagonal
  else zeros w p ell

def accept (R : Routine raw) (A : Number a) (I : Number i) (X : Number x) (K : Number key) (T : Number tile) :
    Truth (fun s=>gate (raw s) (a s) (i s) (x s) (key s) (tile s)) := by
  let side := LayoutView.wire false R A I X
  let same := eqTest side (TileCoordinates.rowWord K T A I)
  let other := eqTest side (TileCoordinates.colWord K T A I)
  let part := whenTrue same (whenTrue other (literal [false]) (literal [true])) (literal [false])
  apply (whenTrue (eqTest (LayoutView.key R X) K) part (literal [false])).convert
  intro s
  by_cases keyOk : LayoutView.keyAt (raw s) (x s)=key s <;>
    by_cases rowOk : LayoutView.wireGroup false (raw s) (a s) (i s) (x s)=(TileCoordinates.sides (key s) (tile s) (a s) (i s)).1 <;>
    by_cases colOk : LayoutView.wireGroup false (raw s) (a s) (i s) (x s)=(TileCoordinates.sides (key s) (tile s) (a s) (i s)).2 <;>
    simp [gate,keyOk,rowOk,colOk] <;> split <;> simp_all

noncomputable def crossingEntry (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell) (L : Number half)
    (A : Number a) (I : Number i) (H : Number h) (Z : Routine z) (R : Routine raw) (X : Number x) (K : Number key)
    (T : Number tile) (B : Number tier) :
    Routine (fun s=>crossing (w s) (p s) (ell s) (half s) (a s) (i s) (h s) (z s) (raw s) (x s) (key s) (tile s) (tier s)) := by
  let d := times (constant 2) L
  let loc := remainder (plus L H) d
  let diag := evaluate sound W P E Z d L H loc
  let left := BinaryNat.fromNumber sound (plus loc (LayoutView.slot R X))
  let right := BinaryNat.fromNumber sound (plus L T)
  let val := CrossingMachine.compute sound W P E A I B (BinaryInt.balance sound left right) Z diag
  exact whenTrue (accept R A I X K T) val (zeroWord W P E)

end Ssc.D1.PacketWeights


