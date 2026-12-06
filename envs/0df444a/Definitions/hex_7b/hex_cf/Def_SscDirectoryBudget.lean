-- Prove2me | Definitions.hex_7b.hex_cf.Def_SscDirectoryBudget
-- name    : SscDirectoryBudget
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:08.92262+00:00
-- url     : https://prove2.me/theorems/7bcf7738-3c91-5bb3-8be8-aaf9df09f582
-- title:
--   Length of a numbered graph directory
-- statement:
--   Give a uniform polynomial bound on the binary representation in terms of the vertices, incidences and entry descriptions.

import Definitions.hex_71.hex_23.Def_SscBirthDirectory
import Definitions.hex_c1.hex_ac.Def_SscReturnStack
import Definitions.hex_85.hex_19.Def_SscWorkflowBracket

namespace Ssc.D1.DirectoryBudget

open WordCode WordFunction WordRecords WordCode.Resources PortDirectory

theorem frameLength (x tail : List Bool) : (framed x tail).length=2*x.length+1+tail.length := by
  simp only [framed,List.length_append,List.length_replicate,List.length_cons]; omega

theorem array {n} (f : Store n) (B : ℕ) (fits : ∀i,(f i).length≤B) : (packed f).length≤n*(2*B+1) := by
  have h := ReturnStack.fits (List.ofFn f) B (fun w hw=>by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact fits i)
  simpa only [ReturnStack.stack,packed,List.length_ofFn] using h

def ports (B : ℕ) := 2*B+1+B*(2*B+1)
def record (B : ℕ) := 2*ports B+1+B
def table (B : ℕ) := B*(2*record B+1)

theorem rowLength {m} (B : ℕ) (ps : List (Fin m)) (tag : List Bool)
    (nodes : m≤B) (len : ps.length≤B) (bits : tag.length≤B) : (row ps tag).length≤record B := by
  have ptr (i : Fin ps.length) : (natWord ps[i.val].val).length≤B := (lengthNat _).le.trans (ps[i.val].isLt.le.trans nodes)
  have ar := (array _ B ptr).trans (Nat.mul_le_mul_right _ len)
  have p : (portList ps).length≤ports B := by
    rw [portList,frameLength,lengthNat]; unfold ports; omega
  rw [row,frameLength]; unfold record; omega

theorem sideLength {v m} (B : ℕ) (port : Fin v→List (Fin m)) (tag : Fin v→List Bool)
    (verts : v≤B) (edges : m≤B) (arity : ∀i,(port i).length≤B) (ref_ : ∀i,(tag i).length≤B) :
    (side port tag).length≤table B :=
  (array _ _ (fun i=>rowLength B (port i) (tag i) edges (arity i) (ref_ i))).trans (Nat.mul_le_mul_right _ verts)

theorem result : ∃D : ℕ,∀ {A : Type} {l r d k} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k)
    (B : ℕ),2≤B → G.edges≤B → G.left≤B → G.right≤B → (∀i,G.arity i≤B) → (∀i,(refs i).write.length≤B) →
    (BirthDirectory.directory G refs).length≤B^D := by
  let n := Bound.size
  let two := Bound.const 2
  let one := Bound.const 1
  let twice := fun (x : Bound)=>Bound.add (.mul two x) one
  let port := Bound.add (twice n) (.mul n (twice n))
  let row := Bound.add (twice port) n
  let side := Bound.mul n (twice row)
  let cost := Bound.add (.add (.mul (.const 6) n) (.const 4)) (.mul (.const 3) side)
  obtain ⟨D,cap⟩ := cost.power
  refine ⟨D,?_⟩
  intro A l r d k G refs B big edges vl vr ar tags
  have left := sideLength B G.leftPort (fun i=>(refs (.inl i)).write) vl edges (fun i=>ar (.inl i)) (fun i=>tags (.inl i))
  have right := sideLength B G.rightPort (fun i=>(refs (.inr i)).write) vr edges (fun i=>ar (.inr i)) (fun i=>tags (.inr i))
  have lim : 6*B+4+3*table B≤B^D := by simpa only [cost,side,row,port,twice,n,two,one,Bound.eval,table,record,ports] using cap B big
  unfold BirthDirectory.directory ChildRows.dir PortDirectory.envelope
  simp only [frameLength,lengthNat]
  omega

end Ssc.D1.DirectoryBudget


