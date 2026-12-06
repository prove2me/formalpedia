-- Prove2me | solution 1 for ssc_d1_recursive_sample
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:23.200118+00:00
-- url     : https://prove2.me/submissions/e3e85513-5b54-405c-a5cc-f3e95530fd99

import Definitions.hex_b1.hex_0d.Def_SscRecursion
import Theorems.hex_40.hex_26.Thm_ssc_d1_sample_from_rows
import Theorems.hex_82.hex_98.Thm_ssc_d1_local_kernel
import Theorems.hex_be.hex_55.Thm_ssc_d1_zero_port
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry
import Theorems.hex_5f.hex_8a.Thm_ssc_d1_lifted_child


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) (ell p : ℕ) (hp : 0<p)
    (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) (P : Ssc.D1.CallPlacement G)
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell), H.edges<G.edges → (v : ℕ) → Ssc.D1.modularTower f ell v)
    (correct : ∀ H smaller v, child H smaller v=Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell H.value)
    (t : Ssc.D1.Grid P.a) (act : Ssc.D1.activeShift P.u t) (z : Ssc.D1.modularTower f ell (Ssc.D1.nodePrecision P.u G.edges p t)) :
    P.sample mon p child t z =
      Ssc.D1.sampleValue P.u p ell f (Ssc.D1.packetCenter P.a) (Ssc.D1.packedPort P.place)
        (Ssc.D1.vertexProduct G.leftPort G.leftEntry) (Ssc.D1.vertexProduct G.rightPort G.rightEntry) t z := by
  classical
  let L := P.layout t act
  let v := Ssc.D1.nodePrecision P.u G.edges p t
  let T := Ssc.D1.modularTower f ell v
  let hom := Ssc.D1.scalarToSample f ell v
  let reduce := Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
  let W := Ssc.D1.portWeight hom P.place t z
  let Q := L.kernelTable v W
  let lv := P.leftGroup L.coord
  let rv := P.rightGroup L.coord
  let lr := P.leftPorts L.coord
  let rr := P.rightPorts L.coord
  let le := Ssc.D1.reduceEntry reduce G.leftEntry
  let re := Ssc.D1.reduceEntry reduce G.rightEntry
  let freeze := Ssc.D1.freezeEntry mon ell v
  let net (g : Fin 64) (β : Ssc.D1.ModeCode (L.counts v) v) := L.liftedChild G freeze W Q lv rv lr rr g β
  have rightInv : Function.RightInverse freeze reduce := fun x => (ssc_d1_frozen_entry mon degree ell v x).1
  have sub (g : Fin 64) (β : Ssc.D1.ModeCode (L.counts v) v) :
      child (net g β) (P.shrink L.coord g) v=L.childContraction W Q lv rv G.leftPort G.rightPort lr rr le re g β :=
    (correct _ _ _).trans (ssc_d1_lifted_child G L P.injective reduce freeze rightInv W Q lv rv lr rr g β
      P.degreeBound P.valid P.packetDegree).2.2.2
  have good : 0<v := by dsimp [v,Ssc.D1.nodePrecision]; omega
  have size : (2:ZMod (2^v))^v=0 := by exact_mod_cast ZMod.natCast_self (2^v)
  have zero : (2:T)^v=0 := by
    simpa only [map_pow,map_ofNat,map_zero] using congrArg (algebraMap (ZMod (2^v)) T) size
  have expansion := ssc_d1_local_kernel L P.injective hom t act.1 rfl v z zero
  have actual := ssc_d1_sample_from_rows L P.injective W Q v good zero expansion (ssc_d1_zero_port hom P.place t z)
    lv rv G.leftPort G.rightPort le re lr rr
  let A := Ssc.D1.vertexProduct G.leftPort G.leftEntry
  let B := Ssc.D1.vertexProduct G.rightPort G.rightEntry
  have left : reduce ∘ A=Ssc.D1.vertexProduct G.leftPort le := by
    funext x
    simp [A,le,Ssc.D1.vertexProduct,Ssc.D1.reduceEntry]
  have right : reduce ∘ B=Ssc.D1.vertexProduct G.rightPort re := by
    funext x
    simp [B,re,Ssc.D1.vertexProduct,Ssc.D1.reduceEntry]
  rw [Ssc.D1.CallPlacement.sample,dif_pos act]
  change L.foldChildren v (fun g β => child (net g β) (P.shrink L.coord g) v) =
    Ssc.D1.deformation (reduce ∘ A) (reduce ∘ B) W
  rw [left,right,actual]
  apply congrArg (L.foldChildren v)
  exact funext (fun g => funext (fun β => sub g β))
