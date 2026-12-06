-- Prove2me | Definitions.hex_63.hex_74.Def_SscNodeStages
-- name    : SscNodeStages
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:03.235951+00:00
-- url     : https://prove2.me/theorems/63742136-e418-5ff2-aa82-3002c314dc55
-- title:
--   Branch equations of the node interpreter
-- statement:
--   Compute the instructions issued by each phase, from the leaf decision through interpolation and child calls.

import Definitions.hex_37.hex_ba.Def_SscNodeRules

namespace Ssc.D1.NodeStages

open WordCode WordFunction WordRecords NodeStore NodeRules

abbrev Word := List Bool

def edit (s : Frame) (phase : ℕ) (xs : List (ℕ×Word)) := packed (update s ((0,natWord phase)::xs))
def again (s : Frame) (ph : ℕ) (xs : List (ℕ×Word)) := ReturnStack.state 0 (edit s ph xs) []
def fresh (g : Word) (d p : ℕ) : Frame :=
  ![natWord 0,g,natWord d,natWord p,natWord 0,natWord 0,[],[],[],[],[],natWord 0,[]]

variable (x : Parameters) (s : Frame)

def enter := if M s≤x.cutoff then ReturnStack.state 3 (framed (s 1) (s 3)) [] else again s 1 []

noncomputable def finish := SampleCache.recover (2*half x s) (half x s) (u x s)
  (NodeDimensions.multiplicity (u x s) (M s)) (s 3).length x.levels x.modulus (framed (natWord (2*half x s)) (s 6))

noncomputable def row :=
  if 2*half x s≤(s 4).length then ReturnStack.state 2 (finish x s) [] else again s 2 [(5,natWord 0),(7,[])]

noncomputable def emptySum := SampleStream.zero x.modulus (v x s) x.levels

noncomputable def atPoint :=
  if x.points≤(s 5).length then again s 1 [(4,natWord ((s 4).length+1)),(5,natWord 0),(6,s 6++framed (framed (natWord (v x s)) (s 7)) []),(7,[])]
  else if NodeDimensions.active (u x s) (s 4).length then
    again s 3 [(8,emptySum x s),(9,GlobalModeTape.startQueue (count x s) (v x s))]
  else again s 2 [(5,natWord ((s 5).length+1)),(7,s 7++(point x s++emptySum x s))]

noncomputable def mode :=
  let advance := ModeCursorTape.advance (s 9)
  let xs := (start advance).drop 1
  if (s 9).length=0 then again s 2 [(5,natWord ((s 5).length+1)),(7,s 7++(point x s++s 8)),(8,[]),(9,[])]
  else if (start advance).length=0 then again s 3 [(9,rest advance)]
  else again s 4 [(9,rest advance),(10,xs),(11,natWord 0),(12,SampleStream.seed x.modulus (v x s) x.levels xs (count x s))]

noncomputable def child := NumberedChild.build (s 1) x.modulus (DirectoryPlan.layout (s 1) (a x s)) (s 10)
  (M s) (a x s) (s 4).length (s 11).length (v x s) x.levels (s 5).length

noncomputable def atGroup :=
  if 64≤(s 11).length then again s 3 [(8,SampleStream.add x.modulus (v x s) x.levels (s 8) (s 12)),(10,[]),(11,natWord 0),(12,[])]
  else ReturnStack.state 1 (packed (fresh (child x s) ((s 2).length+1) (v x s))) (edit s 4 [(11,natWord ((s 11).length+1))])

private theorem lit {n} (b : Word) (z : Store n) : (FrameExpr.literal b).value z=b := rfl
private theorem num {n} (j : ℕ) (z : Store n) : (FrameExpr.number j).value z=natWord j := rfl
private theorem more {n} (e : FrameExpr.Expr n) (z : Store n) : (FrameExpr.inc e).value z=natWord ((e.value z).length+1) := rfl
private theorem cat {n} (a b : FrameExpr.Expr n) (z : Store n) : (FrameExpr.append a b).value z=a.value z++b.value z := rfl
private theorem fst_ {n} (a : FrameExpr.Expr n) (z : Store n) : (FrameExpr.first a).value z=start (a.value z) := rfl
private theorem rst_ {n} (a : FrameExpr.Expr n) (z : Store n) : (FrameExpr.rest a).value z=rest (a.value z) := rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
attribute [local irreducible] packed natWord NodeStore.input start rest

theorem enterWord : run NodeLoop.enter x s=enter x s := by
  simp only [run,NodeLoop.enter,FrameExpr.branch,FrameExpr.ofRoutine,decide_eq_true_eq,edges,cutoff,lengthNat,NodeLoop.leaf,NodeLoop.again,NodeLoop.blank,command,
    FrameExpr.frameValue,dir,prec,lit,edited,List.map_nil,enter,again,edit]

theorem rowWord (alu : BinaryMagnitude.Sound) : run (NodeLoop.startRow alu) x s=row x s := by
  simp only [run,NodeLoop.startRow,FrameExpr.branch,FrameExpr.ofRoutine,decide_eq_true_eq,gridCount,shift,lengthNat,NodeLoop.finish,NodeLoop.again,NodeLoop.blank,
    NodeLoop.zero,command,FrameExpr.frameValue,gridCount,halfWord,width,edges,prec,levels,modulus,rows,lit,num,
    edited,List.map_cons,List.map_nil,row,finish,again,edit,lengthNat]

theorem pointWord (alu : BinaryMagnitude.Sound) : run (NodeLoop.nextPoint alu) x s=atPoint x s := by
  simp only [run,NodeLoop.nextPoint,FrameExpr.branch,FrameExpr.ofRoutine,decide_eq_true_eq,points,sample,lengthNat,width,shift,NodeLoop.again,command,edited,
    NodeLoop.blank,NodeLoop.zero,num,lit,List.map_cons,List.map_nil,more,cat,rows,FrameExpr.frameValue,precision,pairs,NodeRules.pointWord,
    modulus,levels,modes,atPoint,again,edit,emptySum,lengthNat]

theorem modeWord (alu : BinaryMagnitude.Sound) : run (NodeLoop.nextMode alu) x s=mode x s := by
  simp only [run,NodeLoop.nextMode,FrameExpr.branch,FrameExpr.ofRoutine,decide_eq_true_eq,frontier,NodeLoop.zero,num,lengthNat,NodeLoop.again,command,edited,
    NodeLoop.blank,lit,List.map_cons,List.map_nil,more,sample,cat,pairs,NodeRules.pointWord,total,fst_,rst_,modulus,
    levels,modes,precision,mode,again,edit,lengthNat]

theorem groupWord (alu : BinaryMagnitude.Sound) : run (NodeLoop.nextGroup alu) x s=atGroup x s := by
  simp only [run,NodeLoop.nextGroup,FrameExpr.branch,FrameExpr.ofRoutine,decide_eq_true_eq,num,lengthNat,group,NodeLoop.again,NodeLoop.call,command,NodeLoop.blank,NodeLoop.zero,
    edited,lit,List.map_cons,List.map_nil,modulus,precision,levels,total,product,newFrame,more,depth,dir,digits,
    edges,dimension,shift,sample,atGroup,again,child,edit,fresh,lengthNat]

end Ssc.D1.NodeStages


