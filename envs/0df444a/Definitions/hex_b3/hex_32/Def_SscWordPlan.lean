-- Prove2me | Definitions.hex_b3.hex_32.Def_SscWordPlan
-- name    : SscWordPlan
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:48.924282+00:00
-- url     : https://prove2.me/theorems/b332c6e8-ac1b-56c1-873f-c680fd66ae69
-- title:
--   Register programs for encoded ring arithmetic
-- statement:
--   A finite sequence of word operations and arithmetic calls acts on separate public registers. A trace relates actual output to typed operands and results.

import Definitions.hex_b3.hex_fc.Def_SscBinaryWord
import Definitions.hex_e4.hex_b9.Def_SscPointwiseRun

namespace Ssc.D1.WordPlan

open WordCode WordCode.Block WordCode.Resources WordRing CoefficientProgram

abbrev Reg := Fin 24
abbrev View := Reg→List Bool

def publicPort (v : ℕ) : Reg ↪ Fin (v+32) := (Fin.castAddEmb 8).trans (localPort v)
def workspace (v : ℕ) : Fin 5 ↪ Fin (v+32) :=
  (((Fin.castAddEmb 3).trans (Fin.natAddEmb 24)) : Fin 5 ↪ Fin 32).trans (localPort v)

@[simp] theorem pp {v} {i j : Reg} : publicPort v i=publicPort v j ↔ i=j := (publicPort v).injective.eq_iff
@[simp] theorem ww {v} {i j : Fin 5} : workspace v i=workspace v j ↔ i=j := (workspace v).injective.eq_iff
@[simp] theorem pw {v} (i : Reg) (j : Fin 5) : publicPort v i≠workspace v j := by
  intro h; have eq := congrArg Fin.val h; change v+i.val=v+(24+j.val) at eq; omega
@[simp] theorem wp {v} (j : Fin 5) (i : Reg) : workspace v j≠publicPort v i := (pw i j).symm
@[simp] theorem ip {v} (j : Fin v) (i : Reg) : internal v j≠publicPort v i := separate _ _
@[simp] theorem pi {v} (i : Reg) (j : Fin v) : publicPort v i≠internal v j := (ip j i).symm
@[simp] theorem iw {v} (j : Fin v) (i : Fin 5) : internal v j≠workspace v i := separate _ _
@[simp] theorem wi {v} (i : Fin 5) (j : Fin v) : workspace v i≠internal v j := (iw j i).symm

inductive Cmd where
  | bits (op : BinaryWord.Primitive) (dst lhs rhs : Reg)
  | ring (op : Op) (dst lhs rhs : Reg)

def dest : Cmd→Reg
  | .bits _ z _ _ | .ring _ z _ _ => z

def call {v} (K : Kernel v) : Cmd→Word v
  | .bits b z x y => series [assign (workspace v 0) (publicPort v x),assign (workspace v 1) (publicPort v y),
    Allocation.place (workspace v) b.code,assign (publicPort v z) (workspace v 2)]
  | .ring op z x y => series [assign (internal v K.left) (publicPort v x), assign (internal v K.right) (publicPort v y),
    Allocation.place (internal v) (K.code op),assign (publicPort v z) (internal v K.output)]

theorem callPoly {v} (K : Kernel v) (cmd : Cmd) : Poly (call K cmd) := by
  cases cmd with
  | bits b z x y => exact poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
      (poly_seq (Allocation.polynomial _ b.polynomial) (poly_seq (assign_poly _ _) poly_skip)))
  | ring op z x y => exact poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
      (poly_seq (Allocation.polynomial _ (K.time op)) (poly_seq (assign_poly _ _) poly_skip)))

theorem callWrites {v} (K : Kernel v) (cmd : Cmd) (j : Reg) :
    publicPort v j∈(call K cmd).writes ↔ j=dest cmd := by
  cases cmd <;> simp [call,dest,series,seq,skip,assign,Allocation.place,Finset.mem_map]

theorem callSafe {v} (K : Kernel v) (cmd : Cmd) (i : Fin v) (hi : i∈K.settings) :
    internal v i∉(call K cmd).writes := by
  cases cmd with
  | bits b z x y => simp [call,series,seq,skip,assign,Allocation.place,Finset.mem_map]
  | ring op z x y =>
    have a : i≠K.left := fun h=>K.leftFree (h ▸ hi)
    have b : i≠K.right := fun h=>K.rightFree (h ▸ hi)
    simp [call,series,seq,skip,assign,Allocation.place,a,b,K.settingsSafe op i hi]

def program {v} (K : Kernel v) (cs : List Cmd) := series (cs.map (call K))

theorem polynomial {v} (K : Kernel v) (cs : List Cmd) : Poly (program K cs) :=
  series_poly _ (by simp only [List.mem_map]; rintro x ⟨i,_,rfl⟩; exact callPoly K i)

theorem modified {v} (K : Kernel v) (cs : List Cmd) (j : Reg) :
    publicPort v j∈(program K cs).writes ↔ j∈cs.map dest := by
  induction cs with
  | nil => simp [program,series,skip]
  | cons c cs ih =>
    change _∈(call K c).writes∪(program K cs).writes ↔ _
    simp [callWrites,ih]

theorem settingsSafe {v} (K : Kernel v) (cs : List Cmd) (i : Fin v) (hi : i∈K.settings) :
    internal v i∉(program K cs).writes := by
  induction cs with
  | nil => simp [program,series,skip]
  | cons c cs ih =>
    change _∉(call K c).writes∪(program K cs).writes
    simp [ih,callSafe K c i hi]

/-- An abstract trace describes only visible words. Each arithmetic invocation records
the two actual ring elements supplied by those words. -/
inductive One {A} (ops : RingCode A) (enc : A→List Bool) (s : View) : Cmd→View→Prop where
  | bits (b : BinaryWord.Primitive) (z x y : Reg) :
    One ops enc s (.bits b z x y) (Function.update s z (b.eval (s x) (s y)))
  | ring (a b : A) (op : Op) (z x y : Reg) (left : s x=enc a) (right : s y=enc b) :
    One ops enc s (.ring op z x y) (Function.update s z (enc (act ops op a b)))

inductive Trace {A} (ops : RingCode A) (enc : A→List Bool) : View→List Cmd→View→Prop where
  | nil (s) : Trace ops enc s [] s
  | cons {s t u c cs} (first : One ops enc s c t) (rest : Trace ops enc t cs u) : Trace ops enc s (c::cs) u

structure Represents {v} (K : Kernel v) (params : Store v) (s : Store (v+32)) (t : View) : Prop where
  visible (j : Reg) : s (publicPort v j)=t j
  settings : Agrees K.settings (s ∘ internal v) params

private theorem newOutput {v} {K : Kernel v} {params : Store v} {s : Store (v+32)} {t : View}
    (rep : Represents K params s t) (cmd : Cmd) (w : List Bool)
    (h : (call K cmd).proc.result s (publicPort v (dest cmd))=w) :
    Represents K params ((call K cmd).proc.result s) (Function.update t (dest cmd) w) := by
  constructor
  · intro j
    by_cases e : j=dest cmd
    · subst j; simpa using h
    · rw [Function.update_of_ne e,(call K cmd).frame _ (fun hh=>e ((callWrites K cmd j).mp hh))]
      exact rep.visible j
  · intro j hj
    exact ((call K cmd).frame _ (callSafe K cmd j hj) s).trans (rep.settings j hj)

private theorem placedOutput {v V} (e : Fin v ↪ Fin V) (c : Block v) (s : Store V) (p : Fin v) :
    (Allocation.place e c).proc.result s (e p)=c.proc.result (s ∘ e) p := Allocation.atPort e s _ p

theorem runOne {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) {s x cmd y} (before : Represents K params s x)
    (trace : One ops enc x cmd y) : Represents K params ((call K cmd).proc.result s) y := by
  cases trace with
  | bits b z i j =>
    apply newOutput before
    let t := (assign (workspace v 1) (publicPort v j)).proc.result
      ((assign (workspace v 0) (publicPort v i)).proc.result s)
    have l : t (workspace v 0)=x i := by simp only [t,assign,Proc.assign_result,Function.update_of_ne ((workspace v).injective.ne (by decide : (0:Fin 5)≠1)),Function.update_self,before.visible]
    have r : t (workspace v 1)=x j := by simp only [t,assign,Proc.assign_result,Function.update_self,Function.update_of_ne (pw j 0),before.visible]
    let u := (Allocation.place (workspace v) b.code).proc.result t
    change (assign (publicPort v z) (workspace v 2)).proc.result u (publicPort v z)=_
    simp only [assign,Proc.assign_result,Function.update_self]
    rw [show u (workspace v 2)=b.code.proc.result (t ∘ workspace v) 2 from placedOutput _ _ _ _,b.correct]
    exact congrArg₂ b.eval l r
  | ring a b op z i j left right =>
    apply newOutput before
    let t := (assign (internal v K.right) (publicPort v j)).proc.result
      ((assign (internal v K.left) (publicPort v i)).proc.result s)
    have l : t (internal v K.left)=enc a := by simp [t,assign,Function.update_of_ne,K.separate,before.visible,left]
    have r : t (internal v K.right)=enc b := by simp [t,assign,Function.update_of_ne,before.visible,right]
    have parms : Agrees K.settings (t ∘ internal v) params := by
      intro k hk
      have l' : k≠K.left := fun e=>K.leftFree (e ▸ hk)
      have r' : k≠K.right := fun e=>K.rightFree (e ▸ hk)
      change t (internal v k)=params k
      simp [t,assign,Function.update_of_ne,l',r']
      exact before.settings k hk
    let u := (Allocation.place (internal v) (K.code op)).proc.result t
    change (assign (publicPort v z) (internal v K.output)).proc.result u (publicPort v z)=_
    simp only [assign,Proc.assign_result,Function.update_self]
    exact (placedOutput _ _ t K.output).trans (valid op a b (t ∘ internal v) parms l r)

theorem sound {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) {s x cs y} (before : Represents K params s x)
    (trace : Trace ops enc x cs y) : Represents K params ((program K cs).proc.result s) y := by
  induction trace generalizing s with
  | nil => exact before
  | cons first rest ih => exact ih (runOne K params ops enc valid before first)

end Ssc.D1.WordPlan


