-- Prove2me | solution 1 for ssc_d1_block_sample
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:25.858887+00:00
-- url     : https://prove2.me/submissions/78f160a0-04cd-49ba-bdf1-9c2403d042ee

import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points
import Theorems.hex_10.hex_47.Thm_ssc_d1_block_fold
import Theorems.hex_9a.hex_d4.Thm_ssc_d1_computed_rows
import Theorems.hex_40.hex_26.Thm_ssc_d1_sample_from_rows
import Theorems.hex_5f.hex_8a.Thm_ssc_d1_lifted_child
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry
import Theorems.hex_be.hex_55.Thm_ssc_d1_zero_port
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v)))
    (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (P : Ssc.D1.CallPlacement G) (p : ℕ) (hp : 0<p)
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → Ssc.D1.SampleBlock d k v)
    (correct : ∀ H smaller v, 0<v → Ssc.D1.RingCode.decodeTower f v (child H smaller v)=
      Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1) H.value)
    (s : Ssc.D1.Grid P.a) (act : Ssc.D1.activeShift P.u s) (w : Fin (d+1) → Bool) :
    let v := Ssc.D1.nodePrecision P.u G.edges p s
    Ssc.D1.RingCode.decodeTower f v (P.blockSample mon low p child s w)=
      Ssc.D1.sampleValue P.u p (k+1) f (Ssc.D1.packetCenter P.a) (Ssc.D1.packedPort P.place)
        (Ssc.D1.vertexProduct G.leftPort G.leftEntry) (Ssc.D1.vertexProduct G.rightPort G.rightEntry) s
        (Ssc.D1.samplePoint f (k+1) v w) := by
  classical
  let L := P.layout s act
  let v := Ssc.D1.nodePrecision P.u G.edges p s
  let T := Ssc.D1.modularTower f (k+1) v
  let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f v
  let ops := Ssc.D1.RingCode.tower (t:=k) v (low v)
  let scalar := Ssc.D1.RingCode.towerScalar (t:=k) (low v)
  let z := Ssc.D1.RingCode.pointBlock (k:=k) (low v) w
  let hom := Ssc.D1.scalarToSample f (k+1) v
  let red := Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1)
  let W := fun e j => read (L.matrixCode ops v scalar s z e j)
  let Q := fun e tile b => read (L.rowCode ops v scalar (fun h => scalar (h:ZMod (2^v))) s z e tile b)
  let le := Ssc.D1.reduceEntry red G.leftEntry
  let re := Ssc.D1.reduceEntry red G.rightEntry
  let lv := P.leftGroup L.coord
  let rv := P.rightGroup L.coord
  let lr := P.leftPorts L.coord
  let rr := P.rightPorts L.coord
  let freeze := Ssc.D1.freezeEntry mon (k+1) v
  let net (g : Fin 64) (β : Ssc.D1.ModeCode (L.counts v) v) := L.liftedChild G freeze W Q lv rv lr rr g β
  have vp : 0<v := by dsimp [v,Ssc.D1.nodePrecision]; omega
  have fp : 0<f.natDegree := degree ▸ Nat.succ_pos _
  have rightInv : Function.RightInverse freeze red := fun x => (ssc_d1_frozen_entry mon fp (k+1) v x).1
  have sub (g : Fin 64) (β : Ssc.D1.ModeCode (L.counts v) v) :
      read (child (net g β) (P.shrink L.coord g) v)=L.childContraction W Q lv rv G.leftPort G.rightPort lr rr le re g β :=
    (correct _ _ _ vp).trans (ssc_d1_lifted_child G L P.injective red freeze rightInv W Q lv rv lr rr g β
      P.degreeBound P.valid P.packetDegree).2.2.2
  have ⟨entries,expansion⟩ := ssc_d1_computed_rows mon d k v degree vp (low v) (coeff v) L P.injective s act.1 rfl z
  have points := ssc_d1_block_points f d k v (low v)
  have weights : W=Ssc.D1.portWeight hom P.place s (Ssc.D1.samplePoint f (k+1) v w) := by
    funext e j
    exact (entries e j).trans (congrArg (fun value => Ssc.D1.portWeight hom P.place s value e j) (points.2 w))
  have off (e j) (ne : (L.place e).1≠(L.place j).1) : W e j=0 := by
    rw [weights]
    exact ssc_d1_zero_port hom P.place s _ e j ne
  have small : (2:ZMod (2^v))^v=0 := by exact_mod_cast ZMod.natCast_self (2^v)
  have zero : (2:T)^v=0 := by simpa only [map_pow,map_ofNat,map_zero] using congrArg (algebraMap (ZMod (2^v)) T) small
  have actual := ssc_d1_sample_from_rows L P.injective W Q v vp zero expansion off lv rv G.leftPort G.rightPort le re lr rr
  let A := Ssc.D1.vertexProduct G.leftPort G.leftEntry
  let B := Ssc.D1.vertexProduct G.rightPort G.rightEntry
  have left : red ∘ A=Ssc.D1.vertexProduct G.leftPort le := by
    funext x
    simp [A,le,Ssc.D1.vertexProduct,Ssc.D1.reduceEntry]
  have right : red ∘ B=Ssc.D1.vertexProduct G.rightPort re := by
    funext x
    simp [B,re,Ssc.D1.vertexProduct,Ssc.D1.reduceEntry]
  rw [Ssc.D1.CallPlacement.blockSample,dif_pos act]
  change read (L.foldBlocks ops (scalar 1) (scalar 2) v (fun g β => child (net g β) (P.shrink L.coord g) v)) =
    Ssc.D1.deformation (red ∘ A) (red ∘ B) (Ssc.D1.portWeight hom P.place s _)
  have ok : ops.Correct read := (ssc_d1_tower_array mon d k v degree vp (low v) (coeff v)).1
  have one : read (scalar 1)=1 := (points.1 1).trans (map_one _)
  have two : read (scalar 2)=2 := (points.1 2).trans (map_ofNat _ 2)
  rw [ssc_d1_block_fold L ops read ok _ _ one two,left,right,←weights,actual]
  exact congrArg (L.foldChildren v) (funext (fun g => funext (fun β => sub g β)))
