-- Prove2me | Definitions.hex_59.hex_06.Def_SscNativeControl
-- name    : SscNativeControl
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:39.418209+00:00
-- url     : https://prove2.me/theorems/5906f28e-3826-59c1-9e6f-584f6387724b
-- title:
--   Native head movement using two private stacks
-- statement:
--   A fixed stack controller executes each successful transition of a supplied native machine in at most four stack instructions.

import Definitions.hex_a0.hex_b7.Def_SscNativeTape
import Definitions.hex_bb.hex_aa.Def_SscRepeatedProgram

namespace Ssc.NativeStack

open StackCode
open OAI.Algorithms.SubexponentialSAT

/-- The other stacks can hold the caller's graph, interpolation data and suspended calls. -/
structure Ports (k : ℕ) where
  left : Fin k
  right : Fin k
  separate : left≠right

def bodyBits (s : List Symbol) := s.flatMap symbolBits

def frame {k} (p : Ports k) (bank : Banks k) (l r : List Bool) : Banks k :=
  Function.update (Function.update bank p.left l) p.right r

@[simp] theorem frameLeft {k} (p : Ports k) (bank : Banks k) (l r : List Bool) :
    frame p bank l r p.left=l := by simp [frame,p.separate]
@[simp] theorem frameRight {k} (p : Ports k) (bank : Banks k) (l r : List Bool) :
    frame p bank l r p.right=r := by simp [frame]
@[simp] theorem replaceLeft {k} (p : Ports k) (bank : Banks k) (l r z : List Bool) :
    Function.update (frame p bank l r) p.left z=frame p bank z r := by
  funext i
  by_cases a : i=p.left <;> by_cases b : i=p.right <;> simp_all [frame,p.separate,p.separate.symm]
@[simp] theorem replaceRight {k} (p : Ports k) (bank : Banks k) (l r z : List Bool) :
    Function.update (frame p bank l r) p.right z=frame p bank l z := by simp [frame]

theorem bodyCons (x : Symbol) (rest : List Symbol) :
    bodyBits (x::rest)=(symbolPair x).1::(symbolPair x).2::bodyBits rest := by cases x <;> rfl

def decodePair : Bool→Bool→Symbol
  | false,false => .blank
  | false,true => .zero
  | true,false => .one
  | true,true => .sep

@[simp] theorem decodeSymbol (x : Symbol) : decodePair (symbolPair x).1 (symbolPair x).2=x := by cases x <;> rfl

inductive Control (q : ℕ) where
  | current (state : Fin (q+1)) (head : Symbol)
  | pushFirst (rightward : Bool) (state : Fin (q+1)) (first : Bool)
  | takeHead (rightward : Bool) (state : Fin (q+1))
  | takeSecond (rightward : Bool) (state : Fin (q+1)) (first : Bool)
  deriving DecidableEq, Fintype

def put {k} (p : Ports k) (d : Bool) := if d then p.left else p.right
def get {k} (p : Ports k) (d : Bool) := if d then p.right else p.left

/-- The native state and scanned four-symbol letter are stored in finite control. Moving
the native head transfers two bits between the two chosen stacks. -/
def interpreter {k q} (p : Ports k) (M : Machine q) : Program k (Control q)
  | .current i x => match M i x with
    | none => .halt
    | some (j,.write y) => .jump (.current j y)
    | some (j,.move d) =>
      let dir := match d with | .left => false | .right => true
      .access (put p dir) (.push (symbolPair x).2 (.pushFirst dir j (symbolPair x).1))
  | .pushFirst dir j b => .access (put p dir) (.push b (.takeHead dir j))
  | .takeHead dir j => .access (get p dir) (.pop (.current j .blank) (.takeSecond dir j false) (.takeSecond dir j true))
  | .takeSecond dir j b => .access (get p dir) (.pop (.current j .blank) (.current j (decodePair b false)) (.current j (decodePair b true)))

def snapshot {k q} (p : Ports k) (bank : Banks k) (i : Fin (q+1)) (T : Tape) : Control q × Banks k :=
  (.current i T.head,frame p bank (bodyBits T.left) (bodyBits T.right))

abbrev Trace {k q} (p : Ports k) (M : Machine q) := Computation.Trace (exec (interpreter p M))

private theorem onPush {k q} (p : Ports k) (M : Machine q) (dir : Bool) (i j : Fin (q+1))
    (x : Symbol) (s : Banks k) (from_ : interpreter p M (.current i x)=
      .access (put p dir) (.push (symbolPair x).2 (.pushFirst dir j (symbolPair x).1))) :
    Trace p M 2 (.current i x,s) (.takeHead dir j,Function.update s (put p dir)
      ((symbolPair x).1::(symbolPair x).2::s (put p dir))) := by
  refine .cons (b:=(.pushFirst dir j (symbolPair x).1,Function.update s (put p dir) ((symbolPair x).2::s (put p dir)))) (by simp [exec,from_,act]) (.cons ?_ (.refl _))
  simp [exec,interpreter,act]

private theorem onEmpty {k q} (p : Ports k) (M : Machine q) (d : Bool) (j : Fin (q+1)) (s : Banks k)
    (empty : s (get p d)=[]) :
    Trace p M 1 (.takeHead d j,s) (.current j .blank,s) := by
  refine .cons ?_ (.refl _)
  have unchanged : Function.update s (get p d) []=s := by rw [←empty]; exact Function.update_eq_self _ _
  simp [exec,interpreter,act,empty,unchanged]

private theorem onFull {k q} (p : Ports k) (M : Machine q) (d : Bool) (j : Fin (q+1)) (s : Banks k)
    (x : Symbol) (rest : List Bool) (h : s (get p d)=(symbolPair x).1::(symbolPair x).2::rest) :
    Trace p M 2 (.takeHead d j,s) (.current j x,Function.update s (get p d) rest) := by
  refine .cons (b:=(.takeSecond d j (symbolPair x).1,Function.update s (get p d) ((symbolPair x).2::rest))) ?_ (.cons ?_ (.refl _))
  · cases x <;> simp [exec,interpreter,act,h,symbolPair]
  · cases x <;> simp [exec,interpreter,act,symbolPair,decodePair]

theorem executeNativeStep {k q} (p : Ports k) (M : Machine q) (bank : Banks k)
    (i j : Fin (q+1)) (T : Tape) (op : Turing.TM0.Stmt Symbol) (step : M i T.head=some (j,op)) :
    ∃ t≤4, Trace p M t (snapshot p bank i T) (snapshot p bank j (perform T op)) := by
  cases op with
  | write y =>
    refine ⟨1,by decide,.cons ?_ (.refl _)⟩
    simp [snapshot,exec,interpreter,step,perform]
  | move dir =>
    let l := bodyBits T.left
    let r := bodyBits T.right
    cases dir with
    | left =>
      have push := onPush p M false i j T.head (frame p bank l r) (by simp [interpreter,step])
      rw [show put p false=p.right from rfl,frameRight,replaceRight,←bodyCons] at push
      let s := frame p bank l (bodyBits (T.head::T.right))
      change Trace p M 2 (snapshot p bank i T) (.takeHead false j,s) at push
      cases a : T.left with
      | nil =>
        have pop := onEmpty p M false j s (by simp [get,s,l,a,bodyBits])
        refine ⟨3,by decide,?_⟩
        simpa only [perform,move,snapshot,a,List.tail_nil,List.headD_nil,s,l,bodyBits] using push.trans pop
      | cons x xs =>
        have pop := onFull p M false j s x (bodyBits xs) (by simp [get,s,l,a,bodyCons])
        refine ⟨4,by decide,?_⟩
        simpa only [perform,move,snapshot,a,List.tail_cons,List.headD_cons,s,get,Bool.false_eq_true,if_false,replaceLeft] using push.trans pop
    | right =>
      have push := onPush p M true i j T.head (frame p bank l r) (by simp [interpreter,step])
      rw [show put p true=p.left from rfl,frameLeft,replaceLeft,←bodyCons] at push
      let s := frame p bank (bodyBits (T.head::T.left)) r
      change Trace p M 2 (snapshot p bank i T) (.takeHead true j,s) at push
      cases a : T.right with
      | nil =>
        have pop := onEmpty p M true j s (by simp [get,s,r,a,bodyBits])
        refine ⟨3,by decide,?_⟩
        simpa only [perform,move,snapshot,a,List.tail_nil,List.headD_nil,s,r,bodyBits] using push.trans pop
      | cons x xs =>
        have pop := onFull p M true j s x (bodyBits xs) (by simp [get,s,r,a,bodyCons])
        refine ⟨4,by decide,?_⟩
        simpa only [perform,move,snapshot,a,List.tail_cons,List.headD_cons,s,get,if_true,replaceRight] using push.trans pop

end Ssc.NativeStack


