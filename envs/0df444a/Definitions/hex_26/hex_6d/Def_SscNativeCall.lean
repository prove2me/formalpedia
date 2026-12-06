-- Prove2me | Definitions.hex_26.hex_6d.Def_SscNativeCall
-- name    : SscNativeCall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:57.211716+00:00
-- url     : https://prove2.me/theorems/266d3411-d7fe-54cd-baac-55f88985aa3c
-- title:
--   Calling a native machine as a subroutine
-- statement:
--   A finite controller initializes the private tape, runs the supplied machine and collects its separator-terminated output.

import Definitions.hex_59.hex_06.Def_SscNativeControl

namespace Ssc.NativeStack

open StackCode OAI.Algorithms.SubexponentialSAT

inductive CallState (q : ℕ) where
  | enter
  | enterSecond (first : Bool)
  | body (pc : Control q)
  | emptyLeft (x : Symbol)
  | emit (x : Symbol)
  | readFirst
  | readSecond (first : Bool)
  | emptyRight
  | transfer
  | putBit (b : Bool)
  | done
  deriving DecidableEq, Fintype

private def insideOp {q} : Op (Control q) → Op (CallState q)
  | .push x a => .push x (.body a)
  | .peek a b c => .peek (.body a) (.body b) (.body c)
  | .pop a b c => .pop (.body a) (.body b) (.body c)

/-- The right stack holds the encoded query on entry and the output bits on return. The
left scratch stack is empty at both boundaries. All other stacks belong to the caller. -/
def call {k q} (p : Ports k) (M : Machine q) : Program k (CallState q)
  | .enter => .access p.right (.pop (.body (.current 0 .blank)) (.enterSecond false) (.enterSecond true))
  | .enterSecond b => .access p.right (.pop (.body (.current 0 .blank))
      (.body (.current 0 (decodePair b false))) (.body (.current 0 (decodePair b true))))
  | .body c =>
    match interpreter p M c with
    | .halt => match c with | .current _ x => .jump (.emptyLeft x) | _ => .jump .done
    | .jump next => .jump (.body next)
    | .access i op => .access i (insideOp op)
  | .emptyLeft x => .access p.left (.pop (.emit x) (.emptyLeft x) (.emptyLeft x))
  | .emit .zero => .access p.left (.push false .readFirst)
  | .emit .one => .access p.left (.push true .readFirst)
  | .emit _ => .jump .emptyRight
  | .readFirst => .access p.right (.pop (.emit .blank) (.readSecond false) (.readSecond true))
  | .readSecond b => .access p.right (.pop (.emit .blank) (.emit (decodePair b false)) (.emit (decodePair b true)))
  | .emptyRight => .access p.right (.pop .transfer .emptyRight .emptyRight)
  | .transfer => .access p.left (.pop .done (.putBit false) (.putBit true))
  | .putBit b => .access p.right (.push b .transfer)
  | .done => .halt

abbrev CallTrace {k q} (p : Ports k) (M : Machine q) := Computation.Trace (exec (call p M))

theorem entryTrace {k q} (p : Ports k) (M : Machine q) (bank : Banks k) (w : List Symbol) :
    ∃ t≤2, CallTrace p M t (.enter,frame p bank [] (bodyBits w))
      (.body (.current 0 (initial w).head),frame p bank [] (bodyBits (initial w).right)) := by
  cases w with
  | nil => refine ⟨1,by decide,.cons ?_ (.refl _)⟩; simp [exec,call,act,initial,bodyBits]
  | cons x xs =>
    refine ⟨2,by decide,.cons (b:=(.enterSecond (symbolPair x).1,frame p bank [] ((symbolPair x).2::bodyBits xs))) ?_ (.cons ?_ (.refl _))⟩
    · cases x <;> simp [exec,call,act,bodyCons,symbolPair]
    · cases x <;> simp [exec,call,act,symbolPair,decodePair,initial]

private def inCall {k q} (a : Control q × Banks k) : CallState q × Banks k := (.body a.1,a.2)

private theorem insideAct {k q} (i : Fin k) (op : Op (Control q)) (s : Banks k) :
    act i (insideOp op) s=inCall (act i op s) := by
  cases op with
  | push => rfl
  | peek a b c => cases h : s i with
    | nil => simp [insideOp,inCall,act,h]
    | cons x xs => cases x <;> simp [insideOp,inCall,act,h]
  | pop a b c => cases h : s i with
    | nil => simp [insideOp,inCall,act,h]
    | cons x xs => cases x <;> simp [insideOp,inCall,act,h]

private theorem embedCallStep {k q} (p : Ports k) (M : Machine q) {a b : Control q × Banks k}
    (h : exec (interpreter p M) a=some b) : exec (call p M) (inCall a)=some (inCall b) := by
  obtain ⟨q,s⟩ := a
  cases act_ : interpreter p M q with
  | halt => simp [exec,act_] at h
  | jump j => have eq : (j,s)=b := by simpa [exec,act_] using h
              subst b; simp [exec,inCall,call,act_]
  | access i op => have eq : act i op s=b := by simpa [exec,act_] using h
                   subst b; simp [exec,inCall,call,act_,insideAct]

theorem bodyRun {k q n B} (p : Ports k) (M : Machine q) {a b : Control q × Banks k}
    (run : Run (interpreter p M) B a n b) :
    Run (call p M) B (.body a.1,a.2) n (.body b.1,b.2) := by
  induction run with
  | stop _ fit => exact .stop _ fit
  | next fit step _ ih => exact .next fit (embedCallStep p M step) ih

private theorem clearL {k q} (p : Ports k) (M : Machine q) (bank : Banks k) (x : Symbol) (l r : List Bool) :
    CallTrace p M (l.length+1) (.emptyLeft x,frame p bank l r) (.emit x,frame p bank [] r) := by
  induction l with
  | nil => exact .cons (by simp [exec,call,act]) (.refl _)
  | cons b l ih => exact .cons (by cases b <;> simp [exec,call,act]) ih

private theorem clearR {k q} (p : Ports k) (M : Machine q) (bank : Banks k) (l r : List Bool) :
    CallTrace p M (r.length+1) (.emptyRight,frame p bank l r) (.transfer,frame p bank l []) := by
  induction r with
  | nil => exact .cons (by simp [exec,call,act]) (.refl _)
  | cons b r ih => exact .cons (by cases b <;> simp [exec,call,act]) ih

private theorem transferOut {k q} (p : Ports k) (M : Machine q) (bank : Banks k) (l r : List Bool) :
    CallTrace p M (2*l.length+1) (.transfer,frame p bank l r) (.done,frame p bank [] (l.reverse++r)) := by
  induction l generalizing r with
  | nil => exact .cons (by simp [exec,call,act]) (.refl _)
  | cons b l ih =>
    have tail := ih (b::r)
    have h : CallTrace p M (2*l.length+1+1+1) (.transfer,frame p bank (b::l) r) (.done,frame p bank [] (l.reverse++b::r)) :=
      .cons (b:=(.putBit b,frame p bank l r)) (by cases b <;> simp [exec,call,act])
        (.cons (by simp [exec,call,act]) tail)
    simpa [Nat.mul_add,List.append_assoc, Nat.add_assoc] using h

private theorem readSymbol {k q} (p : Ports k) (M : Machine q) (bank : Banks k)
    (l : List Bool) (x : Symbol) (tail : List Symbol) :
    CallTrace p M 2 (.readFirst,frame p bank l (bodyBits (x::tail))) (.emit x,frame p bank l (bodyBits tail)) := by
  refine .cons (b:=(.readSecond (symbolPair x).1,frame p bank l ((symbolPair x).2::bodyBits tail))) ?_ (.cons ?_ (.refl _))
  · cases x <;> simp [exec,call,act,bodyCons,symbolPair]
  · cases x <;> simp [exec,call,act,symbolPair,decodePair]

private def message (bits : List Bool) (rest : List Symbol) := bits.map bit++Symbol.sep::rest

private theorem collectOut {k q} (p : Ports k) (M : Machine q) (bank : Banks k)
    (bits : List Bool) (rest : List Symbol) (acc : List Bool) :
    CallTrace p M (3*bits.length+1) (.emit ((message bits rest).headD .blank),
      frame p bank acc (bodyBits (message bits rest).tail))
      (.emptyRight,frame p bank (bits.reverse++acc) (bodyBits rest)) := by
  induction bits generalizing acc with
  | nil => exact .cons (by simp [message,exec,call,act]) (.refl _)
  | cons b bs ih =>
    cases m : message bs rest with
    | nil => cases bs <;> simp [message] at m
    | cons x xs =>
      have enter : CallTrace p M 1 (.emit (bit b),frame p bank acc (bodyBits (x::xs)))
          (.readFirst,frame p bank (b::acc) (bodyBits (x::xs))) := .cons (by cases b <;> simp [bit,exec,call,act]) (.refl _)
      have read := readSymbol p M bank (b::acc) x xs
      have rest_ := ih (b::acc)
      simp only [m,List.headD_cons,List.tail_cons] at rest_
      have whole := (enter.trans read).trans rest_
      have next : message (b::bs) rest=bit b::x::xs := by
        change bit b::message bs rest=_; rw [m]
      simpa [next,List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using whole

theorem outputTrace {k q} (p : Ports k) (M : Machine q) (bank : Banks k) (j : Fin (q+1)) (T : Tape)
    (bits : List Bool) (rest : List Symbol) (halt : M j T.head=none)
    (content : T.head::T.right=bits.map bit++Symbol.sep::rest) :
    ∃ u≤2*T.left.length+5*bits.length+2*rest.length+5,
      CallTrace p M u (.body (.current j T.head),frame p bank (bodyBits T.left) (bodyBits T.right))
        (.done,frame p bank [] bits) := by
  have first : CallTrace p M 1 (.body (.current j T.head),frame p bank (bodyBits T.left) (bodyBits T.right))
      (.emptyLeft T.head,frame p bank (bodyBits T.left) (bodyBits T.right)) :=
    .cons (by simp [exec,call,interpreter,halt]) (.refl _)
  have clr := clearL p M bank T.head (bodyBits T.left) (bodyBits T.right)
  have emit := collectOut p M bank bits rest []
  have eq : message bits rest=T.head::T.right := content.symm
  simp only [eq,List.headD_cons,List.tail_cons,List.append_nil] at emit
  have clean := clearR p M bank bits.reverse (bodyBits rest)
  have copy := transferOut p M bank bits.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at copy
  have total := ((((first.trans clr).trans emit).trans clean).trans copy)
  refine ⟨_,?_,total⟩
  have len (w : List Symbol) : (bodyBits w).length=2*w.length := by simpa [bodyBits,binaryTape] using binary_length w
  simp only [len]; omega

end Ssc.NativeStack


