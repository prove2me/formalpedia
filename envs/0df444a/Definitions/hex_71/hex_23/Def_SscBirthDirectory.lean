-- Prove2me | Definitions.hex_71.hex_23.Def_SscBirthDirectory
-- name    : SscBirthDirectory
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:21:45.131595+00:00
-- url     : https://prove2.me/theorems/7123eacb-a495-57cf-a301-75ee8f4a1928
-- title:
--   Retained and newly generated child records
-- statement:
--   Identify the concrete child directory with its ordered port network and descriptors and convert it to leaf input.

import Definitions.hex_e7.hex_29.Def_SscNumberedChild
import Definitions.hex_bf.hex_07.Def_SscOrderedChild
import Definitions.hex_4b.hex_99.Def_SscDirectoryFrame
import Definitions.hex_30.hex_40.Def_SscRecordArity

namespace Ssc.D1.BirthDirectory

open WordCode WordFunction

def directory {A : Type} {l r d k} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k) :=
  ChildRows.dir G.leftPort G.rightPort (fun i=>(refs (.inl i)).write) (fun i=>(refs (.inr i)).write)

theorem unpack {A : Type} {l r d k} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k) :
    DirectoryFrame.frame (directory G refs)=G.frameBits refs := DirectoryFrame.network G refs

variable {a d k p : ℕ} {f : Polynomial ℤ} (mon : f.Monic) (G : PortNetwork (integralTower f (k+1)))
    (S : PacketBirth.Data G.left G.right G.edges a d k p)
    (lr : ∀v,∀j∈G.leftPort v,S.L.rowSide j=S.B.leftColors v)
    (rr : ∀v,∀j∈G.rightPort v,S.L.colSide j=S.B.rightColors v)

noncomputable def graph := S.L.orderedChild G (ChildShape.keyOrder G.edges a) (freezeEntry mon (k+1) (p+1))
    (fun e j=>RingCode.decodeTower f (p+1) (S.W e j)) (fun e t j=>RingCode.decodeTower f (p+1) (S.Q e t j))
    S.B.leftColors S.B.rightColors lr rr S.B.target S.β

variable {l r} (old : Fin G.left ⊕ Fin G.right→VertexRecord l r d k)

noncomputable def childRecord : Fin (graph mon G S lr rr).left ⊕ Fin (graph mon G S lr rr).right→VertexRecord l r d k :=
  Sum.elim (fun i=>Sum.elim (fun v=>old (.inl v.val)) (fun v=>old (.inr v.val))
    ((NetworkOrder.retained S.B.leftColors S.B.rightColors S.B.target).decode i))
    (fun j=>S.record ((ChildShape.keyOrder G.edges a).decode j) l r)

theorem childTape :
    ChildShape.expected S.B G.leftPort G.rightPort (fun i=>(old (.inl i)).write) (fun i=>(old (.inr i)).write)
      lr rr (ChildGeneration.labels S)=directory (graph mon G S lr rr) (childRecord mon G S lr rr old) := by
  unfold ChildShape.expected directory ChildRows.dir
  apply congrArg₂ (PortDirectory.envelope _ _ _)
  · change packed _=packed _
    apply congrArg (@packed (NetworkOrder.retained S.B.leftColors S.B.rightColors S.B.target).size)
    funext i
    change ChildShape.oldRow _ _ _ _ _ _ _ _=PortDirectory.row _ _
    apply congrArg (PortDirectory.row _)
    change Sum.elim _ _ ((NetworkOrder.retained _ _ _).decode i)=
      (Sum.elim (fun v=>old (.inl v.val)) (fun v=>old (.inr v.val)) ((NetworkOrder.retained S.B.leftColors S.B.rightColors S.B.target).decode i)).write
    cases (NetworkOrder.retained S.B.leftColors S.B.rightColors S.B.target).decode i <;> rfl
  · rfl

theorem generator (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a)
    (room : packetCopies G.edges a*4096^a*2^a≤3*G.edges) :
    ChildGeneration.stage (directory G old) (ChildGeneration.base S)=directory (graph mon G S lr rr) (childRecord mon G S lr rr old) := by
  rw [←ChildGeneration.decode]
  exact (ChildGeneration.result S sound odd G.leftPort G.rightPort _ _ lr rr room).trans (childTape mon G S lr rr old)

end Ssc.D1.BirthDirectory


