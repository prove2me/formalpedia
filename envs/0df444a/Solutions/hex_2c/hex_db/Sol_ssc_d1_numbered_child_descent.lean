-- Prove2me | solution 1 for ssc_d1_numbered_child_descent
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:35.130528+00:00
-- url     : https://prove2.me/submissions/0b0f11c9-5b38-41d9-8d7d-a766589a19e1

import Definitions.hex_c4.hex_f8.Def_SscCheckedChild
import Theorems.hex_c1.hex_1b.Thm_ssc_d1_port_owner
import Theorems.hex_35.hex_f5.Thm_ssc_d1_ordered_child
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry

open Ssc Ssc.D1

theorem solution {s u a Δ l r d k p : ℕ} {f : Polynomial ℤ} (mon : f.Monic) (dim : f.natDegree=d+1)
    (w z : Fin (d+1)→Bool) (G : PortNetwork (integralTower f (k+1))) (valid : G.Valid Δ)
    (pass : (greedyPlan G a Δ valid).Pass s u Δ)
    (old : Fin G.left ⊕ Fin G.right → VertexRecord l r d k)
    (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a)
    (t : Grid a) (active : activeShift u t) (g : Fin 64) (xs : List ℕ) :
    let B := CheckedChild.forShift G valid pass t active g
    let S := NumberedChild.reference (k:=k) (p:=p) B w z t xs
    let lr := (CheckedChild.rows G valid pass t active g).1
    let rr := (CheckedChild.rows G valid pass t active g).2
    let H := BirthDirectory.graph mon G S lr rr
    let refs := BirthDirectory.childRecord mon G S lr rr old
    let dir := BirthDirectory.directory G old
    let read := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
    let lifted := S.L.liftedChild G (freezeEntry mon (k+1) (p+1)) (fun e j=>read (S.W e j)) (fun e q j=>read (S.Q e q j))
      B.leftColors B.rightColors lr rr g S.β
    xs.length=(GlobalModeTape.labels (p':=p+1) B.layout).size → (∀j∈xs,j<p+2) →
      NumberedChild.build dir (List.ofFn w) (DirectoryPlan.layout dir a) (ModeCursorTape.nums xs) G.edges a t.val g.val
        (p+1) (k+1) (WordOrder.rank z)=BirthDirectory.directory H refs ∧
      H.value=lifted.value ∧ H.Valid Δ ∧ 8*H.edges≤G.edges ∧ H.left+H.right≤G.left+G.right+Fintype.card (ChildGeometry.Group.Key (e:=G.edges) (a:=a)) := by
  intro B S lr rr H refs dir read lifted len small
  have room := CheckedChild.volume G valid pass
  let ends := CheckedChild.ends G valid
  have left (i j) : j∈G.leftPort i ↔ i=(ends j).1 := ((ssc_d1_port_owner G.leftPort valid.1).1 i j).symm.trans eq_comm
  have right (i j) : j∈G.rightPort i ↔ i=(ends j).2 := ((ssc_d1_port_owner G.rightPort valid.2.1).1 i j).symm.trans eq_comm
  have plan : DirectoryPlan.layout dir a=B.tape :=
    (DirectoryPlan.exactLayout G.leftPort G.rightPort _ _ ends left right room).trans (CheckedChild.packed G valid _ g).symm
  have fields := NumberedChild.fullEnv (k:=k) (p:=p) B w z t xs room rfl len small
  have source := BirthDirectory.generator mon G S lr rr old sound odd room
  have value : H.value=lifted.value := by
    have h := TileLayout.orderedReindex G S.L (ChildShape.keyOrder G.edges a)
      (freezeEntry mon (k+1) (p+1)) (fun e j=>read (S.W e j)) (fun e q b=>read (S.Q e q b))
      B.leftColors B.rightColors lr rr g S.β
    exact (congrArg PortNetwork.value h).trans (lifted.valueReorder _ _)
  let red := towerTransfer (residueHom (p+1)) f (k+1)
  let freeze := freezeEntry mon (k+1) (p+1)
  have rt : Function.RightInverse freeze red := fun x=>(ssc_d1_frozen_entry mon (dim ▸ Nat.succ_pos _) (k+1) (p+1) x).1
  have spec := ssc_d1_ordered_child G S.L (ChildShape.keyOrder G.edges a) (CheckedChild.placement G valid pass).injective red freeze rt
    (fun e j=>read (S.W e j)) (fun e q j=>read (S.Q e q j)) B.leftColors B.rightColors lr rr g S.β Δ valid
    (CheckedChild.placement G valid pass).packetDegree
  refine ⟨?_,value,spec.1,pass.2.2.2.2.2.2.2.2.2.2 B.coord g,spec.2.2.1⟩
  unfold NumberedChild.build
  rw [plan]
  exact (congrArg (ChildGeneration.stage dir) fields).trans source
