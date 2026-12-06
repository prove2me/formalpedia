-- Prove2me | Definitions.hex_ed.hex_a3.Def_SscNodeCommands
-- name    : SscNodeCommands
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:22.551107+00:00
-- url     : https://prove2.me/theorems/eda39d1b-390b-5790-83b7-09402867964f
-- title:
--   Instructions at each node phase
-- statement:
--   Identify the exact word instruction and next frame for each branch of the recursive interpreter.

import Definitions.hex_63.hex_74.Def_SscNodeStages
import Definitions.hex_58.hex_46.Def_SscFrameUpdates
import Definitions.hex_d8.hex_c9.Def_SscNodeResume

namespace Ssc.D1.NodeCommands

open WordCode WordFunction WordRecords NodeStore NodeFrame

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

variable (alu : BinaryMagnitude.Sound) (x : Parameters)
noncomputable def run (s : Frame) := (NodeLoop.instruction alu).value (input x s)

theorem dispatch (s : Frame) : run alu x s=
    (if (s 0).length=0 then NodeStages.enter x s else if (s 0).length=1 then NodeStages.row x s
    else if (s 0).length=2 then NodeStages.atPoint x s else if (s 0).length=3 then NodeStages.mode x s else NodeStages.atGroup x s) := by
  unfold run
  rw [NodeStore.stage]
  split_ifs
  · exact NodeStages.enterWord x s
  · exact NodeStages.rowWord x s alu
  · exact NodeStages.pointWord x s alu
  · exact NodeStages.modeWord x s alu
  · exact NodeStages.groupWord x s alu

private theorem at0 (s : Frame) (h : (s 0).length=0) : run alu x s=NodeStages.enter x s := by simp [dispatch,h]
private theorem at1 (s : Frame) (h : (s 0).length=1) : run alu x s=NodeStages.row x s := by simp [dispatch,h]
private theorem at2 (s : Frame) (h : (s 0).length=2) : run alu x s=NodeStages.atPoint x s := by simp [dispatch,h]
private theorem at3 (s : Frame) (h : (s 0).length=3) : run alu x s=NodeStages.mode x s := by simp [dispatch,h]
private theorem at4 (s : Frame) (h : (s 0).length=4) : run alu x s=NodeStages.atGroup x s := by simp [dispatch,h]

variable (N : Node) (t j g : ℕ) (rows pairs total q xs prod : Word)

private theorem ph {N : Node} {n t j : ℕ} {r ps tot q xs : Word} {g : ℕ} {v : Word} :
    ((fields N n t j r ps tot q xs g v) 0).length=n := lengthNat n

private theorem upd {s f : Frame} {p : ℕ} {xs : List (ℕ×Word)} (h : update s ((0,natWord p)::xs)=f) :
    NodeStages.again s p xs=ReturnStack.state 0 (packed f) [] := congrArg (fun t=>ReturnStack.state 0 (packed t) []) h

theorem enterLeaf (leaf : M N≤x.cutoff) :
    run alu x (initial N)=ReturnStack.state 3 (framed N.directory (natWord N.precision)) [] := by
  rw [at0 alu x (initial N) ph,NodeStages.enter,if_pos (show NodeRules.M (initial N)≤x.cutoff from leaf)]
  rfl

theorem enterRows (internal : x.cutoff<M N) :
    run alu x (initial N)=ReturnStack.state 0 (packed (row N 0 [])) [] := by
  rw [at0 alu x (initial N) ph,NodeStages.enter,if_neg (show ¬NodeRules.M (initial N)≤x.cutoff from Nat.not_le.mpr internal)]
  exact upd (FrameUpdates.beginRows N)

theorem beginPoints (more : t<2*half x N) :
    run alu x (row N t rows)=ReturnStack.state 0 (packed (sample N t 0 rows [])) [] := by
  rw [at1 alu x (row N t rows) ph,NodeStages.row,if_neg (by simpa only [row,grid,slot4,lengthNat] using Nat.not_le.mpr more)]
  exact upd (FrameUpdates.beginSamples N t rows)

theorem endRows (done_ : 2*half x N≤t) :
    run alu x (row N t rows)=ReturnStack.state 2 (recovery x N rows) [] := by
  rw [at1 alu x (row N t rows) ph,NodeStages.row,if_pos (by simpa only [row,grid,slot4,lengthNat] using done_)]
  simp only [NodeStages.finish,row,grid,width,edges,slot3,slot6,lengthNat,recovery]

theorem endPoints (done_ : x.points≤j) :
    run alu x (sample N t j rows pairs)=ReturnStack.state 0
      (packed (row N (t+1) (rows++framed (framed (natWord (v x N t)) pairs) []))) [] := by
  rw [at2 alu x (sample N t j rows pairs) ph,NodeStages.atPoint,if_pos (by simpa only [sample,slot5,lengthNat] using done_)]
  simp only [sample,slot4,slot6,slot7,lengthNat,prec]
  exact upd (FrameUpdates.recordRow ..)

theorem beginModes (more : j<x.points) (active : NodeDimensions.active (u x N) t=true) :
    run alu x (sample N t j rows pairs)=ReturnStack.state 0
      (packed (modes N t j rows pairs (zero x N t) (queue x N t))) [] := by
  rw [at2 alu x (sample N t j rows pairs) ph,NodeStages.atPoint,if_neg (by simpa only [sample,slot5,lengthNat] using Nat.not_le.mpr more),
    if_pos (by simpa only [sample,width,slot4,lengthNat] using active)]
  simp only [NodeStages.emptySum,sample,prec,NodeFrame.size,zero,queue]
  exact upd (FrameUpdates.beginModes ..)

theorem inactive (more : j<x.points) (off : NodeDimensions.active (u x N) t=false) :
    run alu x (sample N t j rows pairs)=ReturnStack.state 0 (packed (sample N t (j+1) rows (pairs++(point x N t j++zero x N t)))) [] := by
  rw [at2 alu x (sample N t j rows pairs) ph,NodeStages.atPoint,if_neg (by simpa only [sample,slot5,lengthNat] using Nat.not_le.mpr more),
    if_neg (by simp only [sample,width,slot4,lengthNat,off,Bool.false_eq_true,not_false_eq_true])]
  simp only [NodeStages.emptySum,sample,prec,pt,slot5,slot7,lengthNat,zero]
  exact upd (FrameUpdates.skipSample ..)

theorem endModes :
    run alu x (modes N t j rows pairs total [])=ReturnStack.state 0 (packed (sample N t (j+1) rows (pairs++(point x N t j++total)))) [] := by
  rw [at3 alu x (modes N t j rows pairs total []) ph,NodeStages.mode,if_pos (by rfl)]
  simp only [modes,slot5,slot7,slot8,pt,lengthNat]
  exact upd (FrameUpdates.recordSample ..)

theorem advanceMode (h : q.length≠0) (none_ : (start (ModeCursorTape.advance q)).length=0) :
    run alu x (modes N t j rows pairs total q)=ReturnStack.state 0
      (packed (modes N t j rows pairs total (rest (ModeCursorTape.advance q)))) [] := by
  rw [at3 alu x (modes N t j rows pairs total q) ph,NodeStages.mode]
  split
  · rename_i empty
    exact (h empty).elim
  · split
    · exact upd (FrameUpdates.extendMode N t j rows pairs total q (rest (ModeCursorTape.advance q)))
    · rename_i emit_
      exact (emit_ none_).elim

theorem emitMode (h : q.length≠0) (emit_ : (start (ModeCursorTape.advance q)).length≠0) :
    let next := ModeCursorTape.advance q
    let digits := (start next).drop 1
    run alu x (modes N t j rows pairs total q)=ReturnStack.state 0
      (packed (groups N t j rows pairs total (rest next) digits 0 (seed x N t digits))) [] := by
  dsimp only
  rw [at3 alu x (modes N t j rows pairs total q) ph,NodeStages.mode]
  simp only [modes,slot9,prec,NodeFrame.size,seed]
  rw [if_neg h,if_neg emit_]
  exact upd (FrameUpdates.beginGroups ..)

theorem sumMode (done_ : 64≤g) :
    run alu x (groups N t j rows pairs total q xs g prod)=ReturnStack.state 0
      (packed (modes N t j rows pairs (accumulate x N t total prod) q)) [] := by
  rw [at4 alu x (groups N t j rows pairs total q xs g prod) ph,NodeStages.atGroup,if_pos (by simpa only [groups,slot11,lengthNat] using done_)]
  simp only [groups,prec,slot8,slot12,accumulate]
  exact upd (FrameUpdates.recordMode ..)

theorem descend (more : g<64) :
    run alu x (groups N t j rows pairs total q xs g prod)=ReturnStack.state 1
      (packed (initial (child x N t j g xs))) (packed (groups N t j rows pairs total q xs (g+1) prod)) := by
  rw [at4 alu x (groups N t j rows pairs total q xs g prod) ph,NodeStages.atGroup,if_neg (by simpa only [groups,slot11,lengthNat] using Nat.not_le.mpr more)]
  apply congrArg₂ (ReturnStack.state 1)
  · simp only [NodeStages.child,groups,edges,dim,prec,slot1,slot2,slot4,slot5,slot10,slot11,lengthNat,child]
    rfl
  · simp only [NodeStages.edit,groups,slot11,lengthNat]
    exact congrArg packed (FrameUpdates.nextGroup ..)

theorem resumed (ans : Word) :
    NodeLoop.resume.value ![packed x.fields,packed (groups N t j rows pairs total q xs g prod),ans]=
      packed (groups N t j rows pairs total q xs g (multiply x N t prod ans)) := by
  rw [NodeResume.value]
  simp only [groups,prec,slot12,multiply]
  exact congrArg packed (FrameUpdates.received ..)

end Ssc.D1.NodeCommands


