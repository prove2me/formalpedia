-- Prove2me | Definitions.hex_ca.hex_1e.Def_SscAssignmentTask
-- name    : SscAssignmentTask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:05.445665+00:00
-- url     : https://prove2.me/theorems/ca1ef251-9282-53b6-a35f-6b9a32cbeab5
-- title:
--   Streaming all assignments to a fixed-width mask
-- statement:
--   Invoke the callback once per assignment with polynomial workspace and bounded total transition count.

import Definitions.hex_66.hex_5f.Def_SscTapeTaskWord
import Definitions.hex_7b.hex_cf.Def_SscDirectoryBudget
import Definitions.hex_aa.hex_c9.Def_SscChunkChoice

namespace Ssc.AssignmentTask

open D1 WordCode WordFunction WordRecords WordProcedure TapeTask

def increment : Operation 4 1 where
  input := Fin.castAddEmb 3
  output := 0
  body := WordCounter.program
  eval s := (WordCounter.scan true (s 0)).1
  polynomial := WordCounter.polynomial
  correct s := (WordCounter.run s).1

def flagOp : Operation 4 1 where
  input := Fin.castAddEmb 3
  output := 3
  body := WordCounter.program
  eval s := WordCounter.gate (WordCounter.scan true (s 0)).2
  polynomial := WordCounter.polynomial
  correct s := (WordCounter.run s).2.2.2

def cursor (w j : ℕ) := ChunkChoice.digits w (j%2^w)
def flag (w j : ℕ) : List Bool := if j=2^w then [] else [true]

theorem counted (w j : ℕ) (h : j<2^w) :
    (WordCounter.scan true (cursor w j)).1=cursor w (j+1) ∧
    WordCounter.gate (WordCounter.scan true (cursor w j)).2=flag w (j+1) := by
  let x := cursor w j
  let a := WordCounter.scan true x
  have len : x.length=w := ChunkChoice.width ..
  have v : bitsValue x=j := by unfold x cursor; rw [Nat.mod_eq_of_lt h,ChunkChoice.decode _ _ h]
  have same : a.1.length=w := (WordCounter.width true x).trans len
  have small := WordCounter.below a.1
  rw [same] at small
  have number : bitsValue a.1+2^w*(if a.2 then 1 else 0)=j+1 := by simpa only [a,len,v,if_true] using WordCounter.value true x
  change a.1=cursor w (j+1) ∧ WordCounter.gate a.2=flag w (j+1)
  cases co : a.2 with
  | false =>
    simp [co] at number
    have below : j+1<2^w := by omega
    rw [cursor,Nat.mod_eq_of_lt below,flag,if_neg (Nat.ne_of_lt below)]
    exact ⟨ChunkChoice.equalWord _ _ (same.trans (ChunkChoice.width ..).symm) (number.trans (ChunkChoice.decode _ _ below).symm),rfl⟩
  | true =>
    simp [co] at number
    have limit : j+1=2^w := by omega
    have zero : bitsValue a.1=0 := by omega
    rw [limit,cursor,Nat.mod_self,flag,if_pos rfl]
    exact ⟨ChunkChoice.equalWord _ _ (same.trans (ChunkChoice.width ..).symm)
      (zero.trans (ChunkChoice.decode _ _ (Nat.two_pow_pos w)).symm),rfl⟩

def state (ctx : List Bool) (w j : ℕ) (acc tag : List Bool) := threeWords ctx (framed (cursor w j) acc) tag
def step (f : State→List Bool) (s : State) :=
  let c := start (s 1)
  let z := f (threeWords (s 0) c (rest (s 1)))
  let a := WordCounter.scan true c
  threeWords (s 0) (framed a.1 z) (WordCounter.gate a.2)

variable {f : State→List Bool} (F : Routine f)

def action : ∀i,Routine (fun s=>step f s i) :=
  let c := firstWord (argument (1:Fin 3))
  let a := tailWords (argument (1:Fin 3))
  let z := compose F (arguments (argument (0:Fin 3)) c a)
  arguments (argument 0) (framedWord (one (checked increment) c) z) (one (checked flagOp) c)

def run := TapeTask.loop (transform (action F))

theorem progress (ctx : List Bool) (w j : ℕ) (a tag : List Bool) (h : j<2^w) :
    step f (state ctx w j a tag)=state ctx w (j+1) (f (threeWords ctx (cursor w j) a)) (flag w (j+1)) := by
  simp only [step,state,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,(split ..).1,(split ..).2,
    (counted w j h).1,(counted w j h).2]

theorem scanRun : ∃d,∀ (ctx : List Bool) (w B : ℕ) (acc : ℕ→List Bool),
    2≤B → ctx.length≤B → (∀j≤2^w,2*w+1+(acc j).length≤B) →
    (∀j<2^w,f (threeWords ctx (cursor w j) (acc j))=acc (j+1)) →
    Executes (run F) d B (2^w) (state ctx w 0 (acc 0) []) (state ctx w (2^w) (acc (2^w)) []) := by
  obtain ⟨e,oneStep⟩ := transformRun (action F)
  refine ⟨e+1,?_⟩
  intro ctx w B acc big ctxFit room compute
  let P := transform (action F)
  have one (j : ℕ) (tag : List Bool) (inside : j<2^w) (fitsTag : tag.length≤B) :
      Executes P e B 1 (state ctx w j (acc j) tag) (state ctx w (j+1) (acc (j+1)) (flag w (j+1))) := by
    have fit : Resources.Fits (state ctx w j (acc j) tag) B := by
      apply RecursiveDriver.fit3 ctxFit _ fitsTag
      change (framed (ChunkChoice.digits w _) (acc j)).length≤B
      rw [DirectoryBudget.frameLength,ChunkChoice.width]
      exact room _ inside.le
    have once := oneStep B _ big fit
    rw [progress ctx w j _ tag inside,compute j inside] at once
    exact once
  have walk (remaining j : ℕ) (eq : j+(remaining+1)=2^w) (tag : List Bool) (fitsTag : tag.length≤B) :
      Walk P e B (state ctx w j (acc j) tag) (state ctx w (2^w) (acc (2^w)) []) (remaining+1) := by
    induction remaining generalizing j tag with
    | zero =>
      have done_ : j+1=2^w := by omega
      have once := one j tag (by omega) fitsTag
      rw [done_,flag,if_pos rfl] at once
      exact .last once rfl
    | succ rem ih =>
      have more : j+1≠2^w := by omega
      have sign : flag w (j+1)=[true] := if_neg more
      have once := one j tag (by omega) fitsTag
      rw [sign] at once
      have sub := ih (j+1) (by omega) [true] (by simp; omega)
      have jump := Walk.next once (show (state ctx w (j+1) (acc (j+1)) [true]) 2≠[] by change [true]≠[]; decide) sub
      simpa only [Nat.one_add] using jump
  obtain ⟨k,count⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos w))
  apply repeatRun big
  simpa only [show k+1=2^w from count.symm] using walk k 0 (by omega) [] (by simp)

end Ssc.AssignmentTask


