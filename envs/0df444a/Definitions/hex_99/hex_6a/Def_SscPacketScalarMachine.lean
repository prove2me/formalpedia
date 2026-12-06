-- Prove2me | Definitions.hex_99.hex_6a.Def_SscPacketScalarMachine
-- name    : SscPacketScalarMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:14:55.188695+00:00
-- url     : https://prove2.me/theorems/996a9afc-3bf9-52fc-8d56-be0c3577698d
-- title:
--   Machine inputs for packet coefficients
-- statement:
--   Serialize the parameters for the port entry, crossing coefficient and source moment, and identify the combined output with all three mathematical values.

import Definitions.hex_00.hex_17.Def_SscPacketWeightValues
import Definitions.hex_18.hex_b5.Def_SscPacketSource

namespace Ssc.D1.PacketScalarMachine

open WordCode WordFunction PlacementDigits

def raw (bits : List Bool) : Store 15 := fun j=>PackingPair.index j.val bits

def entries (s : Store 15) :=
  PacketWeights.matrix (s 0) (s 1).length (s 2).length (s 5).length (s 8).length (s 3) (s 4) (s 9).length (s 10).length ++
  (PacketWeights.crossing (s 0) (s 1).length (s 2).length (s 5).length (s 6).length (s 7).length (s 8).length (s 3) (s 4)
    (s 9).length (s 11).length (s 12).length (s 13).length ++
  PacketSource.value (s 0) (s 1).length (s 2).length (s 4) (s 14).length (s 11).length (s 12).length (s 13).length (s 10).length)

noncomputable def program (sound : BinaryMagnitude.Sound) : Routine entries := by
  let x := fun j : Fin 15=>argument j
  let v := fun j : Fin 15=>size (x j)
  let we := PacketWeights.matrixEntry sound (x 0) (v 1) (v 2) (v 5) (v 8) (x 3) (x 4) (v 9) (v 10)
  let qe := PacketWeights.crossingEntry sound (x 0) (v 1) (v 2) (v 5) (v 6) (v 7) (v 8) (x 3) (x 4) (v 9) (v 11) (v 12) (v 13)
  let src := PacketSource.routine sound (x 0) (v 1) (v 2) (x 4) (v 14) (v 11) (v 12) (v 13) (v 10)
  exact join we (join qe src)

noncomputable def machine (sound : BinaryMagnitude.Sound) : Routine (fun s : Store 1=>entries (raw (s 0))) :=
  compose (f:=entries) (g:=fun (j : Fin 15) (s : Store 1)=>PackingPair.index j.val (s 0)) (program sound)
    (fun j=>selectWord (argument (0:Fin 1)) (constant j.val))

variable {l r n a H d k p : ℕ} (colors : Coloring l r (64^a))
  (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) (i : Fin a) (w : Fin (d+1)→Bool)
  (shift : Grid a) (z : SampleBlock d k (p+1)) (e j : Fin n) (t : Tile (Fin H×Labels a 64) i.val) (b : ℕ)

def input := packed (![List.ofFn w,natWord (p+1),natWord (k+1),(TapeCodec.block d k (p+1)).write z,LayoutView.stored colors place,
  natWord (2^a),natWord a,natWord i.val,natWord shift.val,natWord e.val,natWord j.val,natWord (keyNumber t.1),
  natWord t.2.val,natWord b,natWord (2^(i.val+1))] : Store 15)

def sourceValue (t : Tile (Fin H×Labels a 64) i.val) (b : ℕ) (j : Fin n) :=
  let low := RingCode.bitVector (p:=p+1) w
  if j∈tileEdges place i.val t then RingCode.towerScalar (t:=k) low (((place j).2.val/2^(i.val+1))^b:ℕ)
  else (RingCode.tower (t:=k) (p+1) low).zero

theorem sourceCorrect :
    PacketSource.value (List.ofFn w) (p+1) (k+1) (LayoutView.stored colors place) (2^(i.val+1))
      (keyNumber t.1) t.2.val b j.val=(TapeCodec.block d k (p+1)).write (sourceValue (p:=p) (k:=k) place i w t b j) := by
  have test : PacketSource.tileMatch (LayoutView.stored colors place) (2^(i.val+1)) (keyNumber t.1) t.2.val j.val=
      decide (j∈tileEdges place i.val t) := by
    apply Bool.eq_iff_iff.mpr
    rw [PacketSource.tileMatch,(LayoutView.locations colors place j).1,(LayoutView.locations colors place j).2]
    simp only [decide_eq_true_eq,PacketWeights.keyEq,tileEdges,Finset.mem_filter,Finset.mem_univ,true_and,tileAt,Prod.mk.injEq,Fin.ext_iff]
    rcases t with ⟨key,slot⟩; simp [Prod.ext_iff,Fin.ext_iff]
  rw [PacketSource.value,test]; unfold sourceValue
  by_cases hit : j∈tileEdges place i.val t
  · simp only [hit,decide_true,if_true,(LayoutView.locations colors place j).2,CrossingMachine.embedded,GridSample.scalar,Int.cast_natCast]
  · simp only [hit,decide_false,Bool.false_eq_true,if_false]
    exact PacketWeights.zeroValue w

def output :=
  let L := PacketWeights.layout place i
  let low := RingCode.bitVector (p:=p+1) w
  let ops := RingCode.tower (t:=k) (p+1) low
  let scalar := RingCode.towerScalar (t:=k) low
  let enc := (TapeCodec.block d k (p+1)).write
  enc (L.matrixCode ops (p+1) scalar shift z e j) ++
    (enc (L.rowCode ops (p+1) scalar (fun v : ℤ=>scalar (v:ZMod (2^(p+1)))) shift z e t b) ++
    enc (sourceValue (p:=p) (k:=k) place i w t b j))

theorem correct (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) :
    entries (raw (input colors place i w shift z e j t b))=output place i w shift z e j t b := by
  have decode (s : Store 15) : raw (packed s)=s := funext (PackingScore.atIndex s)
  rw [input,decode]
  change PacketWeights.matrix (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length (natWord (2^a)).length
    (natWord shift.val).length ((TapeCodec.block d k (p+1)).write z) (LayoutView.stored colors place) (natWord e.val).length (natWord j.val).length ++
    (PacketWeights.crossing (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length (natWord (2^a)).length (natWord a).length
      (natWord i.val).length (natWord shift.val).length ((TapeCodec.block d k (p+1)).write z) (LayoutView.stored colors place)
      (natWord e.val).length (natWord (keyNumber t.1)).length (natWord t.2.val).length (natWord b).length ++
    PacketSource.value (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length (LayoutView.stored colors place)
      (natWord (2^(i.val+1))).length (natWord (keyNumber t.1)).length (natWord t.2.val).length (natWord b).length (natWord j.val).length)=_
  simp only [lengthNat]
  exact congrArg₂ List.append (PacketWeights.matrixValue colors place i sound odd w shift z e j)
    (congrArg₂ List.append (PacketWeights.crossingValue colors place i sound odd w shift z e t b)
      (sourceCorrect (p:=p) (k:=k) colors place i w j t b))

end Ssc.D1.PacketScalarMachine


