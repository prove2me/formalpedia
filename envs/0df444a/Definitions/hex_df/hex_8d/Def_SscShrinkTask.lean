-- Prove2me | Definitions.hex_df.hex_8d.Def_SscShrinkTask
-- name    : SscShrinkTask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:46.049639+00:00
-- url     : https://prove2.me/theorems/df8d6af4-5ce3-5017-9c13-92c0233adf72
-- title:
--   Physical machine for fingerprint replay
-- statement:
--   Alternate degree computation with the deterministic shrinking rule.

import Definitions.hex_5d.hex_a5.Def_SscShrinkWord
import Definitions.hex_58.hex_3f.Def_SscDegreeRun
import Definitions.hex_84.hex_00.Def_SscShrinkBudget

namespace Ssc.ShrinkTask

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverTests CoverQueryTask

def cfg (ctx : List Bool) (ell q : ℕ) := framed (CursorTask.config ctx ell) (natWord q)
def firstWindow (m : ℕ) := framed (emptyMask m) (natWord m)
def record (x w : List Bool) (i : ℕ) := rawWords x w (natWord i)

def initState (s : State) := threeWords (s 0) (record (s 1) (firstWindow (s 1).length) 0) [true]
noncomputable def initCode : Columns initState :=
  let x := argument (1:Fin 3)
  let m := size x
  arguments (argument 0) (triple x (framedWord (noneSelected m) m) (constant 0)) (literal [true])

def prepState (s : State) :=
  let w := entry (s 1) 1
  let m := (entry (s 1) 0).length
  let parameter := FamilyFold.layout (start (s 0)) (ShrinkWord.context w)
  threeWords (framed parameter (framed (s 0) (s 1))) (emptyMask m) (DegreeScan.base m)

noncomputable def prepCode : Columns prepState :=
  let c := argument (0:Fin 3)
  let st := argument (1:Fin 3)
  let w := arg st 1
  let m := size (arg st 0)
  let params := framedWord (firstWord c) (ShrinkWord.boundsWord w)
  arguments (framedWord params (framedWord c st)) (noneSelected m) (DegreeScan.startWord m)

def updateState (s : State) :=
  let saved := rest (s 0)
  let c := start saved
  let st := rest saved
  let x := entry st 0
  let w := entry st 1
  let i := (entry st 2).length+1
  let out := ShrinkWord.advance (rest c).length x w (s 2)
  threeWords c (record x out i) (CursorTask.flagAt i x.length)

noncomputable def updateCode (alu : BinaryMagnitude.Sound) : Columns updateState := by
  let saved := tailWords (argument (0:Fin 3))
  let c := firstWord saved
  let st := tailWords saved
  let x := arg st 0
  let i := plus (size (arg st 2)) (constant 1)
  let w := ShrinkWord.stepWord alu (size (tailWords c)) x (arg st 1) (argument 2)
  let gate := whenTrue (strict i (plus (size x) (constant 1))) (literal [true]) (literal [])
  apply arguments c (triple x w i) (gate.convert (fun s=>by simp only [CursorTask.flagAt,decide_eq_true_eq]))

def doneState (s : State) :=
  let w := entry (s 1) 1
  threeWords (s 0) (ShrinkWord.joinMask (start w).length (start w) (rest w)) []
noncomputable def doneCode : Columns doneState :=
  let w := arg (argument (1:Fin 3)) 1
  arguments (argument 0) (ShrinkWord.joins (size (firstWord w)) (firstWord w) (tailWords w)) (literal [])

noncomputable def body (P : TapeTask.Program) (alu : BinaryMagnitude.Sound) := invoke prepCode (updateCode alu) (DegreeScan.compute P alu)
noncomputable def program (P : TapeTask.Program) (alu : BinaryMagnitude.Sound) := drive initCode doneCode (body P alu)

theorem full (m : ℕ) : natWord m=write (Finset.univ : Finset (Fin m)) := by
  apply List.ext_getElem
  · simp [natWord,write]
  · intro j hj hk; simp [natWord,write]

theorem firstEq (m : ℕ) : firstWindow m=ShrinkWord.window (Shrink.start m) := by rw [firstWindow,emptyEq,full]; rfl

def stateAt {m : ℕ} (ctx : List Bool) (F : Family m) (ell q : ℕ) (X : Finset (Fin m)) (i : ℕ) :=
  let w := Shrink.atRound (small F ell) q X i
  threeWords (cfg ctx ell q) (record (write X) (ShrinkWord.window w) i) (CursorTask.flagAt i m)
def memo {m : ℕ} (ctx : List Bool) (ell q i : ℕ) (X : Finset (Fin m)) (w : Shrink.Window m) :=
  framed (cfg ctx ell q) (record (write X) (ShrinkWord.window w) i)
def parameters {m : ℕ} (ctx : List Bool) (ell : ℕ) (w : Shrink.Window m) :=
  FamilyFold.layout (CursorTask.config ctx ell) (DegreeScan.env w)

theorem startAt {m : ℕ} (ctx : List Bool) (F : Family m) (ell q : ℕ) (X : Finset (Fin m)) :
    initState (threeWords (cfg ctx ell q) (write X) [])=stateAt ctx F ell q X 0 := by
  simp only [initState,stateAt,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,show (write X).length=m by simp [write],
    firstEq,Shrink.atRound,CursorTask.flagAt,Nat.zero_lt_succ,if_true]

theorem prepared {m : ℕ} (ctx : List Bool) (F : Family m) (ell q : ℕ) (X : Finset (Fin m)) (i : ℕ) :
    let w := Shrink.atRound (small F ell) q X i
    prepState (stateAt ctx F ell q X i)=TapeCall.wrapped (threeWords (parameters ctx ell w) (write (∅:Finset (Fin m))) (DegreeScan.base m))
      (memo ctx ell q i X w) := by
  intro w
  simp only [prepState,stateAt,record,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,atZero,atOne,cfg,(split ..).1,
    show (write X).length=m by simp [write],emptyEq,ShrinkWord.envEq]
  funext k; fin_cases k <;> rfl

theorem updateRaw (par tab c x w : List Bool) (i : ℕ) :
    updateState (TapeCall.wrapped (threeWords par [] tab) (framed c (record x w i)))=
    threeWords c (record x (ShrinkWord.advance (rest c).length x w tab) (i+1)) (CursorTask.flagAt (i+1) x.length) := by
  simp only [updateState,TapeCall.wrapped,Function.update_self,Function.update_of_ne (by decide : (2:Fin 3)≠0),
    threeWords,Matrix.cons_val_zero,(split ..).1,(split ..).2,record,atZero,atOne,atTwo,lengthNat]
  rfl

theorem updated {m : ℕ} (ctx : List Bool) (F : Family m) (ell q : ℕ) (X : Finset (Fin m)) (i : ℕ) :
    let G := small F ell
    let w := Shrink.atRound G q X i
    updateState (TapeCall.wrapped (threeWords (parameters ctx ell w) [] (DegreeScan.table (Shrink.degree (Shrink.pool G w))))
      (memo ctx ell q i X w))=stateAt ctx F ell q X (i+1) := by
  intro G w
  rw [memo,updateRaw]
  change threeWords _ (record _ (ShrinkWord.advance (rest (cfg ctx ell q)).length _ _ _) _) (CursorTask.flagAt (i+1) (write X).length)=
    threeWords _ (record _ (ShrinkWord.window (Shrink.step G q X w)) _) (CursorTask.flagAt (i+1) m)
  rw [show (rest (cfg ctx ell q)).length=q by rw [cfg,(split ..).2,lengthNat],ShrinkWord.stepEq,
    show (write X).length=m by simp [write]]

theorem result {m : ℕ} (ctx : List Bool) (F : Family m) (ell q : ℕ) (X : Finset (Fin m)) :
    doneState (stateAt ctx F ell q X (m+1))=threeWords (cfg ctx ell q) (write (Shrink.output (small F ell) q X)) [] := by
  let w := Shrink.atRound (small F ell) q X m
  have end_ : Shrink.atRound (small F ell) q X (m+1)=w := by
    change Shrink.step _ _ _ w=w; rw [Shrink.step,if_pos (Shrink.stopped _ _ _)]
  simp only [doneState,stateAt,end_,record,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,atOne,ShrinkWord.window,
    (split ..).1,(split ..).2,show (write w.1).length=m by simp [write],ShrinkWord.joined,Shrink.output]
  rfl

end Ssc.ShrinkTask


