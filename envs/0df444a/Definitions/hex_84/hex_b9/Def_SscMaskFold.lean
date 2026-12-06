-- Prove2me | Definitions.hex_84.hex_b9.Def_SscMaskFold
-- name    : SscMaskFold
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:12.440122+00:00
-- url     : https://prove2.me/theorems/84b9ac29-2c47-5139-938d-e3165ea6c16e
-- title:
--   Iterating over all fixed-width words
-- statement:
--   A physical workflow invokes its callback once per bit mask, including the sole word of width zero.

import Definitions.hex_b3.hex_24.Def_SscTapeFolds
import Definitions.hex_ca.hex_1e.Def_SscAssignmentTask

namespace Ssc.MaskFold

open D1 WordCode WordFunction WordRecords Resources TapeTask AssignmentTask

def present (s : State) := threeWords (s 0) (start (s 1)) (rest (s 1))
def after (s : State) :=
  let step := WordCounter.scan true (s 1)
  threeWords (s 0) (framed step.1 (s 2)) (WordCounter.gate step.2)
def inCode : Columns present := arguments (argument 0) (firstWord (argument 1)) (tailWords (argument 1))
def outCode : Columns after := arguments (argument 0) (framedWord (one (checked increment) (argument 1)) (argument 2)) (one (checked flagOp) (argument 1))
def body (P : Program) := sequence (transform inCode) (sequence P (transform outCode))

def tag (w j : ℕ) := if j=0 then [] else AssignmentTask.flag w j

theorem run (P : Program) (d : ℕ) : ∃e,∀ {w B fee : ℕ} (ctx : List Bool) (a : ℕ→List Bool),
    2≤B → 0<fee → ctx.length≤B → (∀j≤2^w,2*w+1+(a j).length≤B) →
    (∀j<2^w,Executes P d B fee (threeWords ctx (cursor w j) (a j)) (threeWords ctx (cursor w j) (a (j+1)))) →
    Executes (loop (body P)) e B (2^w*fee) (state ctx w 0 (a 0) []) (state ctx w (2^w) (a (2^w)) []) := by
  obtain ⟨u,pr⟩ := transformRun inCode
  obtain ⟨v,cl⟩ := transformRun outCode
  obtain ⟨t,tr⟩ := sequenceRun P (transform outCode) d v
  obtain ⟨r,once⟩ := sequenceRun (transform inCode) (sequence P (transform outCode)) u t
  refine ⟨r+2+1,?_⟩
  intro w B fee ctx a big positive ctxRoom room visit
  let frames (j : ℕ) := state ctx w j (a j) (tag w j)
  have pos := Nat.two_pow_pos w
  have stop : tag w (2^w)=[] := by simp [tag,AssignmentTask.flag,Nat.ne_of_gt pos]
  have live (j : ℕ) (hj : 0<j) (hj' : j<2^w) : tag w j≠[] := by simp [tag,AssignmentTask.flag,Nat.ne_of_gt hj,Nat.ne_of_lt hj']
  have step (j : ℕ) (hj : j<2^w) : Executes (body P) (r+2) B fee (frames j) (frames (j+1)) := by
    let x := threeWords ctx (cursor w j) (a j)
    let y := threeWords ctx (cursor w j) (a (j+1))
    have r1 := room j hj.le
    have r2 := room (j+1) (by omega)
    have length_ : (cursor w j).length=w := ChunkChoice.width ..
    have flagFit : (tag w j).length≤B := by simp only [tag,AssignmentTask.flag]; split <;> (try split) <;> simp <;> omega
    have framesFit : Fits (frames j) B := RecursiveDriver.fit3 ctxRoom (by rw [DirectoryBudget.frameLength,length_];omega) flagFit
    have xf : Fits x B := RecursiveDriver.fit3 ctxRoom (by omega) (by omega)
    have yf : Fits y B := RecursiveDriver.fit3 ctxRoom (by omega) (by omega)
    have opening : present (frames j)=x := by simp only [present,frames,state,x,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,(split ..).1,(split ..).2]
    have closing : after y=frames (j+1) := by
      simp only [after,y,frames,state,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,tag,Nat.succ_ne_zero,if_false,(counted w j hj).1,(counted w j hj).2]
      rfl
    have openRun := pr B _ big framesFit
    rw [opening] at openRun
    have closeRun := cl B _ big yf
    rw [closing] at closeRun
    have path := once big framesFit xf openRun (tr big xf yf (visit j hj) closeRun)
    apply charge path (by omega)
    have b4 := Nat.pow_le_pow_left big 2
    have bfee := Nat.mul_le_mul_right fee b4
    omega
  have plan := rounds frames (2^w) pos big step (fun j hj hj'=>live j hj hj') stop
  have zeroTag : tag w 0=[] := rfl
  simpa only [frames,zeroTag,stop] using plan

end Ssc.MaskFold


