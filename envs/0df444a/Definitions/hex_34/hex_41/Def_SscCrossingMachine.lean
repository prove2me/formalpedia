-- Prove2me | Definitions.hex_34.hex_41.Def_SscCrossingMachine
-- name    : SscCrossingMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:50.610651+00:00
-- url     : https://prove2.me/theorems/34412335-3c7b-5f42-b24d-0813755f269b
-- title:
--   Crossing quotients
-- statement:
--   A polynomial tape program for the finite-ring crossing quotient after removing the prescribed powers of two.

import Definitions.hex_18.hex_2b.Def_SscTowerLoop
import Definitions.hex_27.hex_b3.Def_SscOrderMachine

namespace Ssc.D1.CrossingMachine

open WordCode WordCode.WordFunction

def raw (w : List Bool) (p ell a i v b : ℕ) (one two d z diagonal : List Bool) :=
  let mul := TowerFunction.applyWord .mul w p ell
  let alpha := TowerLoop.applyWords false w p ell one two (a-v)
  let beta := TowerLoop.applyWords false w p ell one two (i-v)
  let den := TowerFunction.applyWord .add w p ell d (mul two (mul alpha z))
  let inv := TowerLoop.applyWords true w p ell one den p
  mul (mul (mul (mul alpha z) diagonal) inv) (TowerLoop.applyWords false w p ell one (mul beta inv) b)

variable {n : ℕ} {w x y one two den : Store n→List Bool} {p ell a i v b : Store n→ℕ}

def routine (W : Routine w) (P : Number p) (E : Number ell) (A : Number a) (I : Number i) (V : Number v) (B : Number b)
    (U : Routine one) (T : Routine two) (D : Routine den) (Z : Routine x) (Y : Routine y) :
    Routine (fun s=>raw (w s) (p s) (ell s) (a s) (i s) (v s) (b s) (one s) (two s) (den s) (x s) (y s)) := by
  let alpha := TowerLoop.compute false W P E U T (GridConstruction.difference A V)
  let beta := TowerLoop.compute false W P E U T (GridConstruction.difference I V)
  let az := TowerFunction.call .mul W P E alpha Z
  let d := TowerFunction.call .add W P E D (TowerFunction.call .mul W P E T az)
  let inv := TowerLoop.compute true W P E U d P
  let pow := TowerLoop.compute false W P E U (TowerFunction.call .mul W P E beta inv) B
  exact TowerFunction.call .mul W P E (TowerFunction.call .mul W P E (TowerFunction.call .mul W P E az Y) inv) pow

theorem alu (sound : TowerFunction.Sound) (op : WordRing.Op) {d k p : ℕ} (w : Fin (d+1)→Bool)
    (x y : SampleBlock d k (p+1)) :
    let enc := (TapeCodec.block d k (p+1)).write
    let ops := RingCode.tower (t:=k) (p+1) (RingCode.bitVector w)
    TowerFunction.applyWord op (List.ofFn w) (p+1) (k+1) (enc x) (enc y)=enc (WordRing.act ops op x y) :=
  TowerFunction.applied sound op d k p w x y

theorem power (sound : TowerFunction.Sound) {d k p : ℕ} (w : Fin (d+1)→Bool) (one x : SampleBlock d k (p+1)) (n : ℕ) :
    let enc := (TapeCodec.block d k (p+1)).write
    let ops := RingCode.tower (t:=k) (p+1) (RingCode.bitVector w)
    TowerLoop.applyWords false (List.ofFn w) (p+1) (k+1) (enc one) (enc x) n=enc (ops.power one x n) :=
  TowerLoop.run sound w one x n false

theorem inverse (sound : TowerFunction.Sound) {d k p : ℕ} (w : Fin (d+1)→Bool) (one x : SampleBlock d k (p+1)) (n : ℕ) :
    let enc := (TapeCodec.block d k (p+1)).write
    let ops := RingCode.tower (t:=k) (p+1) (RingCode.bitVector w)
    TowerLoop.applyWords true (List.ofFn w) (p+1) (k+1) (enc one) (enc x) n=enc (ops.refineInverse one x n one) :=
  TowerLoop.run sound w one x n true

theorem evaluated (sound : TowerFunction.Sound) {d k p : ℕ} (w : Fin (d+1)→Bool) (a i v b : ℕ) (odd : ℤ)
    (integer : ℤ→SampleBlock d k (p+1)) (z diagonal : SampleBlock d k (p+1)) :
    let enc := (TapeCodec.block d k (p+1)).write
    let ops := RingCode.tower (t:=k) (p+1) (RingCode.bitVector w)
    raw (List.ofFn w) (p+1) (k+1) a i v b (enc (integer 1)) (enc (integer 2)) (enc (integer odd)) (enc z) (enc diagonal)=
      enc (ops.crossingQuotient integer (p+1) a i v odd z diagonal b) := by
  simp only [raw,RingCode.crossingQuotient,power sound,inverse sound,alu sound,WordRing.act]

noncomputable def intWord {j : Store n→ℤ} (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell)
    (J : BinaryInt.Parts j) :
    Routine (fun s=>WordChunk.padded (GridSample.blockSize (w s) (p s) (ell s)) ((TapeCodec.residue (p s)).write ((j s):ZMod (2^(p s))))) :=
  BinaryMagnitude.pad (ResidueFunction.integer sound P J) (times E (times (size W) P))

def embedded (w : List Bool) (p ell : ℕ) (j : ℤ) :=
  WordChunk.padded (GridSample.blockSize w p ell) ((TapeCodec.residue p).write (j:ZMod (2^p)))

def value (w : List Bool) (p ell a i b : ℕ) (h : ℤ) (z diagonal : List Bool) :=
  let v := oddOrder i h
  raw w p ell a i v b (embedded w p ell 1) (embedded w p ell 2) (embedded w p ell (h/2^v)) z diagonal

noncomputable def compute {h : Store n→ℤ} (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell)
    (A : Number a) (I : Number i) (B : Number b) (H : BinaryInt.Parts h) (Z : Routine x) (Y : Routine y) :
    Routine (fun s=>value (w s) (p s) (ell s) (a s) (i s) (b s) (h s) (x s) (y s)) :=
  routine W P E A I (OrderMachine.order sound I H) B
    (intWord sound W P E (BinaryInt.constInt 1)) (intWord sound W P E (BinaryInt.constInt 2))
    (intWord sound W P E (OrderMachine.oddPart sound I H)) Z Y

theorem result (sound : TowerFunction.Sound) {d k p : ℕ} (w : Fin (d+1)→Bool) (a i b : ℕ) (h : ℤ)
    (z diagonal : SampleBlock d k (p+1)) :
    let enc := (TapeCodec.block d k (p+1)).write
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    let v := oddOrder i h
    value (List.ofFn w) (p+1) (k+1) a i b h (enc z) (enc diagonal)=enc (ops.crossingQuotient
      (fun j : ℤ=>RingCode.towerScalar low (j:ZMod (2^(p+1)))) (p+1) a i v (h/2^v) z diagonal b) := by
  dsimp only
  unfold value embedded
  simp only [GridSample.scalar]
  exact evaluated sound w a i (oddOrder i h) b (h/2^(oddOrder i h))
    (fun j : ℤ=>RingCode.towerScalar (t:=k) (RingCode.bitVector (p:=p+1) w) (j:ZMod (2^(p+1)))) z diagonal

end Ssc.D1.CrossingMachine


