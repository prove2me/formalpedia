-- Prove2me | Definitions.hex_a0.hex_b7.Def_SscNativeTape
-- name    : SscNativeTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:19.801958+00:00
-- url     : https://prove2.me/theorems/a0b77d7b-19ae-5502-be86-5f6bfe93e485
-- title:
--   Finite representation of visited tape cells
-- statement:
--   A scanned symbol and two adjacent words represent a native TM tape. Both words stay within the original run's visited interval.

import Definitions.hex_ae.hex_90.Def_SscStackMovement

namespace Ssc.NativeStack

/-- Lists hold the cells strictly to the left and right of the current head, nearest first. -/
structure Tape where
  left : List Symbol
  head : Symbol
  right : List Symbol

def realize (t : Tape) : Turing.Tape Symbol := Turing.Tape.mk₂ t.left (t.head::t.right)

def initial (word : List Symbol) : Tape := ⟨[],word.headD .blank,word.tail⟩

theorem actualInput (w : List Symbol) : realize (initial w)=Turing.Tape.mk₂ [] w := by
  cases w <;> rfl

def move (t : Tape) (d : Turing.Dir) : Tape :=
  match d with
  | .left => ⟨t.left.tail,t.left.headD .blank,t.head::t.right⟩
  | .right => ⟨t.head::t.left,t.right.headD .blank,t.right.tail⟩

theorem actualMove (t : Tape) (d : Turing.Dir) : (realize t).move d = realize (move t d) := by
  obtain ⟨l,x,r⟩ := t
  cases d with
  | left => cases l <;> rfl
  | right => cases r <;> rfl

def perform (t : Tape) : Turing.TM0.Stmt Symbol → Tape
  | .move d => move t d
  | .write x => { t with head := x }

def offset : Turing.TM0.Stmt Symbol → ℤ
  | .move .left => -1
  | .move .right => 1
  | .write _ => 0

def native {q} (i : Fin (q+1)) (t : Tape) (pos : ℤ) : Cfg q × ℤ := (⟨i,realize t⟩,pos)

theorem actualStep {q} (M : Machine q) (i j : Fin (q+1)) (t : Tape) (pos : ℤ) (op : Turing.TM0.Stmt Symbol)
    (h : M i t.head=some (j,op)) :
    advance M (native i t pos)=some (native j (perform t op) (pos+offset op)) := by
  have hd : (realize t).head=t.head := rfl
  cases op with
  | move d => cases d <;> simp [advance,native,hd,Turing.TM0.step,displacement,h,offset,perform,actualMove]
  | write x => simp [advance,native,hd,Turing.TM0.step,displacement,h,offset,perform]; rfl

/-- The represented left and right lists fit inside the same visited interval as the native tape. -/
def Bounded (t : Tape) (lo hi pos : ℤ) : Prop :=
  (t.left.length:ℤ)≤pos-lo ∧ (t.right.length:ℤ)≤hi-pos

theorem initialBound (word : List Symbol) {lo hi : ℤ} (l : lo≤0) (h : 0≤hi) (cover : (word.length:ℤ)≤hi+1) :
    Bounded (initial word) lo hi 0 := by
  cases word <;> simp [Bounded,initial] at * <;> omega

theorem nextBound (t : Tape) (op : Turing.TM0.Stmt Symbol) {lo hi pos : ℤ}
    (before : Bounded t lo hi pos) (l : lo≤pos+offset op) (h : pos+offset op≤hi) :
    Bounded (perform t op) lo hi (pos+offset op) := by
  obtain ⟨x,y⟩ := before
  cases op with
  | write s => simpa [Bounded,perform,offset] using And.intro x y
  | move d =>
    cases d with
    | left => cases a : t.left <;> simp [Bounded,perform,move,offset,a] at * <;> omega
    | right => cases a : t.right <;> simp [Bounded,perform,move,offset,a] at * <;> omega

end Ssc.NativeStack


