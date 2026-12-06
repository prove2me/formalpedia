-- Prove2me | Definitions.hex_fb.hex_cc.Def_SscCoverBuild
-- name    : SscCoverBuild
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:33:00.72127+00:00
-- url     : https://prove2.me/theorems/fbcc158e-28f2-5580-8fae-de75a7cc7b9a
-- title:
--   Construction of the Set Cover constraint network
-- statement:
--   Reads a packed incidence matrix and guess, then emits the external encoding of every vertex and port.

import Definitions.hex_93.hex_fa.Def_SscCoverFields
import Definitions.hex_d3.hex_1f.Def_SscGridExternal

namespace Ssc.CoverBuild

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask CoverFields CoverGrid

variable {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (zpos : 0<z) (g : List Bool)
def key (sets : Fin m→Finset (Fin n)) (z : ℕ) (guess : List Bool) := rawWords (context sets) (natWord z) guess

@[simp] theorem nkey : elts (key sets z g)=n := by simp only [elts,ctx,key,context,atZero,lengthNat]
@[simp] theorem mkey : setsN (key sets z g)=m := by simp only [setsN,ctx,key,context,atZero,atOne,lengthNat]
@[simp] theorem zkey : groups (key sets z g)=z := by simp only [groups,key,atOne,lengthNat]
@[simp] theorem matrixKey : CoverFields.matrix (key sets z g)=CoverMasks.matrix sets := by simp only [CoverFields.matrix,ctx,key,context,atZero,atTwo]
@[simp] theorem sizeKey (p q : ℕ) : CoverFields.sizeOf (key sets z g) p q=(CoverPool.pool sets z p q).card := by
  simp only [CoverFields.sizeOf,mask,nkey,mkey,zkey,matrixKey,CoverPool.countExact]

def data := CoverPool.graph sets zpos (quota (key sets z g)) (fun p=>cap (key sets z g) p.val)

theorem widths : CoverFields.width (key sets z g)=CoverGrid.width (data sets zpos g) := by
  funext p q; simp only [CoverFields.width,sizeKey]; rfl

theorem labels (col : Bool) (p q : ℕ) : ids col (key sets z g) p q=
    packed (fun j : Fin (CoverPool.pool sets z p q).card=>natWord
      (if col then (CoverPool.edge sets z p q j).2.val else (CoverPool.edge sets z p q j).1.val)) := by
  unfold ids
  rw [sizeKey]
  apply arrayEq
  intro j
  have eq := CoverPool.entryExact sets z p q j
  simp only [CoverFields.table,mask,nkey,mkey,zkey,matrixKey]
  exact congrArg natWord (by cases col <;> first | exact eq.1 | exact eq.2)

theorem pLeft (p q : ℕ) : piece false (key sets z g) p q=(leftPiece (data sets zpos g) p q).encode := by
  simp only [piece,Bool.false_eq_true,if_false,sizeKey,labels,widths sets zpos g]; rfl

theorem pRight (p q : ℕ) : piece true (key sets z g) p q=(rightPiece (data sets zpos g) p q).encode := by
  simp only [piece,if_true,sizeKey,labels,widths sets zpos g]; rfl

theorem rowDesc (p : Fin z) :
    desc false (key sets z g) p.val=(rowView (data sets zpos g) p).encode := by
  have bits : target false (key sets z g) p.val=List.replicate m false := by simp [target,CoverTests.emptyMask,make,mkey]
  have all_ := arrayEq (fun j=>piece false (key sets z g) p.val j) (fun q : Fin z=>(leftPiece (data sets zpos g) p.val q.val).encode)
    (fun q=>pLeft sets zpos g p.val q.val)
  simp only [desc,Bool.false_eq_true,if_false,bits,zkey,all_]
  rfl

theorem colDesc (q : Fin z) :
    desc true (key sets z g) q.val=(colView (data sets zpos g) q).encode := by
  let D := data sets zpos g
  have bits : target true (key sets z g) q.val=List.ofFn (fun u=>decide (D.col u=q)) := by
    simp only [target,if_true,nkey,zkey,make,List.ofFn_eq_map]
    rw [show List.range n=(List.finRange n).map Fin.val by simp,List.map_map]
    apply List.map_congr_left
    intro i _
    change decide (i.val%z=q.val)=decide (CoverPool.group zpos i=q)
    simp [CoverPool.group,Fin.ext_iff]
  have all_ := arrayEq (fun j=>piece true (key sets z g) j q.val) (fun p : Fin z=>(rightPiece D p.val q.val).encode)
    (fun p=>pRight sets zpos g p.val q.val)
  simp only [desc,if_true,bits,zkey,all_]
  rfl

def word (x : List Bool) (s : ℕ) := GridExternal.encode s (groups x) (CoverFields.width x) (desc false x) (desc true x)

noncomputable def code (alu : BinaryMagnitude.Sound) {b : ℕ} {x : Store b→List Bool} {s : Store b→ℕ} (X : Routine x) (S : Number s) :
    Routine (fun a=>word (x a) (s a)) :=
  GridExternal.writer (@widthCode alu) (fun A H=>description alu false A H) (fun A H=>description alu true A H) X (groupCode X) S

theorem built (s : ℕ) : word (key sets z g) s=NativeStack.bodyBits (D1.encode (network (data sets zpos g) s)) := by
  rw [word,zkey,widths sets zpos g,←GridExternal.exactInput]
  change (D1.encode (GridPorts.input s z _ _ _)).flatMap symbolBits=(D1.encode (GridPorts.input s z _ _ _)).flatMap symbolBits
  rw [funext (rowDesc sets zpos g),funext (colDesc sets zpos g)]

end Ssc.CoverBuild


