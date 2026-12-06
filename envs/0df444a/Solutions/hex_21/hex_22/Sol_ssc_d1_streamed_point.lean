-- Prove2me | solution 1 for ssc_d1_streamed_point
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:51.129392+00:00
-- url     : https://prove2.me/submissions/372b4444-7dc6-4d59-96e2-1bc9da38401a

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls
import Definitions.hex_32.hex_33.Def_SscSampleStream
import Theorems.hex_85.hex_49.Thm_ssc_d1_streamed_sample
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_21.hex_58.Thm_ssc_d1_tower_decoder_injective
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points

open Ssc Ssc.D1

private theorem streamedAt {A n a d k v : ℕ} {f : Polynomial ℤ} (mon : f.Monic) (dim : f.natDegree=d+1)
    (vp : 0<v) (sound : TowerFunction.Sound) (w : Fin (d+1)→Bool)
    (coef : ∀i : Fin (d+1),(RingCode.bitVector (p:=v) w).get i=(f.coeff i.val:ZMod (2^v)))
    (L : TileLayout (Fin A×Labels a 64) n a 64) (child : Fin 64→ModeCode (L.counts v) v→SampleBlock d k v) :
    let low := RingCode.bitVector (p:=v) w
    let enc := (TapeCodec.block d k v).write
    SampleStream.value (List.ofFn w) v (k+1) (GlobalModeTape.labels (p':=v) L).size
      (fun xs g=>enc (child g (readModeWord v (GlobalModeTape.order L) xs)))=
      enc (L.foldBlocks (RingCode.tower (t:=k) v low) (RingCode.towerScalar low 1) (RingCode.towerScalar low 2) v child) := by
  cases v with
  | zero => omega
  | succ v => exact ssc_d1_streamed_sample mon dim sound w coef L child

private theorem offWord {d k v} {f : Polynomial ℤ} (mon : f.Monic) (dim : f.natDegree=d+1) (vp : 0<v)
    (w : Fin (d+1)→Bool) (coef : ∀i : Fin (d+1),(RingCode.bitVector (p:=v) w).get i=(f.coeff i.val:ZMod (2^v))) :
    SampleStream.zero (List.ofFn w) v (k+1)=(TapeCodec.block d k v).write (RingCode.tower (t:=k) v (RingCode.bitVector w)).zero := by
  cases v with
  | zero => omega
  | succ v =>
    let low := RingCode.bitVector (p:=v+1) w
    let ops := RingCode.tower (t:=k) (v+1) low
    let read := RingCode.decodeTower (d:=d) (t:=k) f (v+1)
    have left : read (RingCode.towerScalar low 0)=0 := ((ssc_d1_block_points f d k (v+1) low).1 0).trans (map_zero _)
    have right : read ops.zero=0 := (ssc_d1_tower_array mon d k (v+1) dim (Nat.succ_pos _) low coef).1.1
    have same := ssc_d1_tower_decoder_injective mon v d k dim (left.trans right.symm)
    simpa only [SampleStream.zero,CrossingMachine.embedded,Int.cast_zero] using (GridSample.scalar (k:=k) (p:=v+1) w 0).trans (congrArg (TapeCodec.block d k (v+1)).write same)

open Classical in
theorem solution {f : Polynomial ℤ} (mon : f.Monic) {d k : ℕ} (dim : f.natDegree=d+1)
    (sound : TowerFunction.Sound) (w : Fin (d+1)→Bool)
    (coef : ∀v (i : Fin (d+1)),(RingCode.bitVector (p:=v) w).get i=(f.coeff i.val:ZMod (2^v)))
    (G : PortNetwork (integralTower f (k+1))) (P : CallPlacement G) (p : ℕ) (hp : 0<p)
    (child : ∀H : PortNetwork (integralTower f (k+1)),H.edges<G.edges→(v : ℕ)→SampleBlock d k v) (t : Grid P.a) (z : Fin (d+1)→Bool) :
    let v := nodePrecision P.u G.edges p t
    let low := fun v=>RingCode.bitVector (p:=v) w
    let enc := (TapeCodec.block d k v).write
    (if h : activeShift P.u t then
      let L := P.layout t h
      SampleStream.value (List.ofFn w) v (k+1) (GlobalModeTape.labels (p':=v) L).size (fun xs g=>
        let β := readModeWord v (GlobalModeTape.order L) xs
        enc (child (P.blockChild mon low p t h z g β) (P.shrink L.coord g) v))
    else SampleStream.zero (List.ofFn w) v (k+1))=enc (P.blockSample mon low p child t z) := by
  classical
  intro v low enc
  have pos : 0<v := by dsimp [v,nodePrecision]; omega
  by_cases a : activeShift P.u t
  · rw [dif_pos a,CallPlacement.blockSample,dif_pos a]
    let L := P.layout t a
    let calls := fun g β=>child (P.blockChild mon low p t a z g β) (P.shrink L.coord g) v
    exact streamedAt mon dim pos sound w (coef v) L calls
  · rw [dif_neg a,CallPlacement.blockSample,dif_neg a]
    exact offWord mon dim pos w (coef v)
