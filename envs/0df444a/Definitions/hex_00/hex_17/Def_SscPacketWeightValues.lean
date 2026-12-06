-- Prove2me | Definitions.hex_00.hex_17.Def_SscPacketWeightValues
-- name    : SscPacketWeightValues
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:14:34.383926+00:00
-- url     : https://prove2.me/theorems/00175bcb-c2d2-5b74-9413-3d73000531c2
-- title:
--   Correctness of packet coefficients
-- statement:
--   Identify both numerical weight programs with the port matrix and row definitions on every packed layout.

import Definitions.hex_45.hex_4f.Def_SscPacketWeights

namespace Ssc.D1.PacketWeights

open WordCode WordCode.WordFunction PlacementDigits

def Integral (a : ℕ) := ∀ (c h r : Grid a) (q : ℚ),q∈gridCoefficients c h r→Odd q.den

theorem weightValue (sound : TowerFunction.Sound) {a d k p : ℕ} (integral : Integral a)
    (w : Fin (d+1)→Bool) (c h r : Grid a) (z : SampleBlock d k (p+1)) :
    let low := RingCode.bitVector (p:=p+1) w
    let enc := (TapeCodec.block d k (p+1)).write
    let ops := RingCode.tower (t:=k) (p+1) low
    weight (List.ofFn w) (p+1) (k+1) (enc z) (2^(a+1)) c.val h.val r.val=
      enc (ops.gridEvaluation (p+1) (RingCode.towerScalar low) c h r z) := by
  change GridSample.horner ![List.ofFn w,natWord (p+1),natWord (k+1),(TapeCodec.block d k (p+1)).write z,
    GridFractions.compute (natWord (2^(a+1))).length (natWord c.val).length (natWord h.val).length (natWord r.val).length]=_
  simp only [lengthNat,GridFractions.correct]
  exact GridSample.fromTable sound w _ (integral c h r) z

theorem zeroValue {d k p : ℕ} (w : Fin (d+1)→Bool) :
    zeros (List.ofFn w) p (k+1)=(TapeCodec.block d k p).write (RingCode.tower (t:=k) p (RingCode.bitVector w)).zero := by
  rw [zeros,GridSample.blockSize,List.length_ofFn,TowerWords.blockZero]
  simpa [TowerWords.mask] using EntryEncoding.padZero [] ((k+1)*((d+1)*p))

theorem keyEq {H a} (j k : Fin H×Labels a 64) : keyNumber j=keyNumber k ↔ j=k :=
  ⟨fun h=>(NetworkOrder.keys H a 64).decode.symm.injective (Fin.ext h),fun h=>congrArg _ h⟩

theorem center (a : ℕ) : (packetCenter a).val=2^a :=
  ZMod.val_natCast_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos a; omega)

theorem disp {a : ℕ} (x y : Fin (2^a)) : (displacementIndex x y).val=(2^a+y.val-x.val)%(2^(a+1)) :=
  ZMod.val_natCast _ _

theorem endpoints {a H} (key : Fin H×Labels a 64) (i : Fin a) (slot : Fin (2^(i.val+1))) :
    let s := tileGroups (fun k : Fin H×Labels a 64=>k.2 i) (key,slot)
    TileCoordinates.sides (keyNumber key) slot.val a i.val=(s.1.val,s.2.val) := by
  have b : PlacementDigits.flag slot.val i.val=slot.val.testBit i.val := by rw [Nat.testBit_eq_decide_div_mod_eq]; rfl
  simp only [TileCoordinates.sides,TileCoordinates.keySymbols,b,tileGroups]
  cases slot.val.testBit i.val <;> rfl

variable {l r n a H : ℕ} (colors : Coloring l r (64^a)) (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) (i : Fin a)
abbrev layout := (⟨place,fun k=>k.2 i,i⟩ : TileLayout (Fin H×Labels a 64) n a 64)

theorem matrixValue (sound : TowerFunction.Sound) (integral : Integral a) {d k p : ℕ} (w : Fin (d+1)→Bool)
    (shift : Grid a) (z : SampleBlock d k (p+1)) (e j : Fin n) :
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    let enc := (TapeCodec.block d k (p+1)).write
    matrix (List.ofFn w) (p+1) (k+1) (2^a) shift.val (enc z) (LayoutView.stored colors place) e.val j.val=
      enc ((layout place i).matrixCode ops (p+1) (RingCode.towerScalar low) shift z e j) := by
  dsimp only
  have scale : 2*2^a=2^(a+1) := (pow_succ' (2:ℕ) a).symm
  by_cases same : (place e).1=(place j).1
  · have sameKeys := (keyEq _ _).mpr same
    simp only [matrix,(LayoutView.locations colors place e).1,(LayoutView.locations colors place j).1,sameKeys,if_true,
      (LayoutView.locations colors place j).2,(LayoutView.locations colors place e).2,scale]
    change _=(TapeCodec.block d k (p+1)).write (if (place e).1=(place j).1 then _ else _)
    rw [if_pos same]
    have h := weightValue sound integral w (packetCenter a) shift (displacementIndex (place e).2 (place j).2) z
    simpa only [center,disp] using h
  · have different := (keyEq _ _).not.mpr same
    simp only [matrix,(LayoutView.locations colors place e).1,(LayoutView.locations colors place j).1,different,if_false]
    change _=(TapeCodec.block d k (p+1)).write (if (place e).1=(place j).1 then _ else _)
    rw [if_neg same]; exact zeroValue w

theorem gateExact (e : Fin n) (t : (layout place i).Addresses) :
    let L := layout place i
    gate (LayoutView.stored colors place) a i.val e.val (keyNumber t.1) t.2.val=
      decide ((place e).1=t.1 ∧ L.rowSide e=(L.endpoints t).1 ∧ L.rowSide e≠(L.endpoints t).2) := by
  dsimp only
  have side := (LayoutView.sidesOf colors place i e).1
  have dst := endpoints t.1 i t.2
  rw [gate,(LayoutView.locations colors place e).1,side,dst]
  simp only [keyEq,ne_eq,Fin.val_inj]; rfl

theorem crossingValue (sound : TowerFunction.Sound) (integral : Integral a) {d k p : ℕ} (w : Fin (d+1)→Bool)
    (shift : Grid a) (z : SampleBlock d k (p+1)) (e : Fin n) (t : (layout place i).Addresses) (b : ℕ) :
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    let scalar := RingCode.towerScalar (t:=k) low
    let enc := (TapeCodec.block d k (p+1)).write
    crossing (List.ofFn w) (p+1) (k+1) (2^a) a i.val shift.val (enc z) (LayoutView.stored colors place)
      e.val (keyNumber t.1) t.2.val b=enc ((layout place i).rowCode ops (p+1) scalar (fun j : ℤ=>scalar (j:ZMod (2^(p+1)))) shift z e t b) := by
  dsimp only
  rw [crossing,gateExact]; simp only [decide_eq_true_eq,TileLayout.rowCode,TileLayout.explicitTable]
  by_cases active : (place e).1=t.1 ∧ (layout place i).rowSide e=((layout place i).endpoints t).1 ∧ (layout place i).rowSide e≠((layout place i).endpoints t).2
  · simp only [if_pos active]
    rw [(LayoutView.locations colors place e).2]
    have diag := weightValue sound integral w (packetCenter a) shift (packetCenter a+shift) z
    dsimp only at diag
    rw [ZMod.val_add,center] at diag
    have scale : 2*2^a=2^(a+1) := (pow_succ' (2:ℕ) a).symm
    rw [scale,diag]
    have off : offset (2^a) shift.val (place e).2.val t.2.val=centeredGridRep (packetCenter a) shift-(t.2.val:ℤ)+(place e).2.val := by
      rw [offset,centeredGridRep,ZMod.val_add,center,scale]; push_cast; ring
    rw [off]
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    exact CrossingMachine.result sound (d:=d) (k:=k) (p:=p) w a i.val b
      (centeredGridRep (packetCenter a) shift-(t.2.val:ℤ)+(place e).2.val) z
      (ops.gridEvaluation (p+1) (RingCode.towerScalar low) (packetCenter a) shift (packetCenter a+shift) z)
  · simp only [if_neg active]; exact zeroValue w

end Ssc.D1.PacketWeights


