-- Prove2me | Definitions.hex_e4.hex_f5.Def_DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
-- name    : DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:00:58.411131+00:00
-- url     : https://prove2.me/theorems/e4f5928a-61b0-554f-ae35-ef09f7862f44
-- title:
--   D module Submission.AdaptiveNative.MiddleGradeTraversalRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_a9.hex_38.Def_DSubmissionAdaptiveNativeMiddleLayerCost

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Full middle-grade descent and ascent against one boundary port

A descending stage saves its result as a bank reference. Ascending stages retrieve
the matching retained grade and invoke the physical injection program. Copying the
short tape of references during descent is included in the local work bound.
-/

namespace AdaptiveDFT.MiddleGradeTraversalRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGradeInjectionRAM
noncomputable section

def fst {r : Port} {s a b : Ty} (f : Code false r s (p a b)) := Code.comp f (.atom .fst)
def snd {r : Port} {s a b : Ty} (f : Code false r s (p a b)) := Code.comp f (.atom .snd)
def op {r : Port} {s : Ty} (n : NOp) (f g : Code false r s w) := Code.comp (.fork f g) (.atom (.int n))
def get {r : Port} {s t : Ty} (f : Code false r s (a t)) (g : Code false r s w) := Code.comp (.fork f g) (.atom .look)

theorem seq {r : Port} {s t u : Ty} (h : Handler r) {f : Code false r s t} {g : Code false r t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {r : Port} {s t u : Ty} (h : Handler r) {f : Code false r s t} {g : Code false r s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

abbrev Hist (cl : Paint) := a (Bank cl)
abbrev Start (cl : Paint) := p w (Bank cl)
abbrev Desc (cl : Paint) := p (Start cl) (p w (Hist cl))
abbrev Asc (cl : Paint) := p w (Hist cl)
abbrev Acc (cl : Paint) := p sc (Bank cl)
abbrev Rise (cl : Paint) := p (Asc cl) (p w (Acc cl))

def push {r : Port} {a : Ty} : Code false r (p (a.a) a) (a.a) :=
  let size : Code false r (p (a.a) a) w := .comp (.atom .fst) (.atom .len)
  .tab (op .add size (.atom (.lit 1)))
    (.ifz (op .lt (.atom .snd) (.comp (.atom .fst) size)) (snd (.atom .fst))
      (get (fst (.atom .fst)) (.atom .snd)))

def pushed {α : Type} (z : α) (X : Tape α) (y : α) :=
  Tape.tab (X.len+1) fun j => if j<X.len then X.look j z else y

theorem push_ok {r : Port} {a : Ty} (h : Handler r) (X : Tape a.T) (y : a.T) (cap : ℕ)
    (hc : X.len+1 ≤ cap) :
    ((push (a:=a)).run h (X,y)).OK (pushed a.blank X y) (60*(X.len+2)) cap := by
  let size : Code false r (p a.a a) w := .comp (.atom .fst) (.atom .len)
  let cell : Code false r (p (p a.a a) w) a :=
    .ifz (op .lt (.atom .snd) (.comp (.atom .fst) size)) (snd (.atom .fst))
      (get (fst (.atom .fst)) (.atom .snd))
  have row (j : ℕ) (_ : j < X.len+1) : (cell.run h ((X,y),j)).OK
      (if j<X.len then X.look j a.blank else y) 35 cap := by
    by_cases hj : j < X.len <;> refine ⟨?_,?_,?_,?_⟩ <;>
      simp [cell,size,fst,snd,op,get,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,hj] <;> omega
  have ht := Bill.tab_ok (fun _ => 35) (X.len+1) cap a.blank hc row
  have hs : ((op .add size (.atom (.lit 1))).run h (X,y)).OK (X.len+1) 8 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,size,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]
    omega
  exact ((hs.pass ht).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

def seed (cl : Paint) : Code false (PortB cl) (Start cl) (Hist cl) :=
  .tab (.atom (.lit 1)) (snd (.atom .fst))

def old {cl : Paint} : Code false (PortB cl) (Desc cl) (Hist cl) := snd (.atom .snd)
def index {cl : Paint} : Code false (PortB cl) (Desc cl) w := fst (.atom .snd)
def rank {cl : Paint} : Code false (PortB cl) (Desc cl) w := op .sub (fst (.atom .fst)) index
def request {cl : Paint} : Code false (PortB cl) (Desc cl) (Boundary cl) :=
  .fork (.fork rank (op .sub rank (.atom (.lit 1)))) (get old index)
def lower (cl : Paint) : Code false (PortB cl) (Desc cl) (Hist cl) :=
  .comp (.fork old (.comp request .call)) push

/-- Downward loop, including allocation of the original grade slot. -/
def descend (cl : Paint) : Code false (PortB cl) (Start cl) (Hist cl) :=
  .loop (.atom .fst) (seed cl) (lower cl)

def down (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (top : Data) : ℕ → Data
  | 0 => top
  | n+1 => (route ((t-n,t-n-1),down cl route t top n)).val

def history (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (top : Data) : ℕ → Tape Data
  | 0 => Tape.tab 1 fun _ => top
  | n+1 => pushed (Tape.empty _) (history cl route t top n) (down cl route t top (n+1))

@[simp] theorem history_len (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (top : Data) (n : ℕ) :
    (history cl route t top n).len = n+1 := by
  induction n <;> simp [history, pushed, *]

theorem history_at (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (top : Data)
    (n j : ℕ) (hj : j ≤ n) : (history cl route t top n).look j (Tape.empty _) = down cl route t top j := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; simp [history,down,Tape.look_tab]
  | succ n ih =>
    simp only [history,pushed,Tape.look_tab,history_len,if_pos (show j<n+1+1 by omega)]
    by_cases h : j<n+1
    · rw [if_pos h,ih (by omega)]
    · obtain rfl : j=n+1 := by omega
      simp

def downBill (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (top : Data) (i : ℕ) :=
  route ((t-i,t-i-1), down cl route t top i)

theorem descend_ok (cl : Paint) (route : Handler (PortB cl)) (t cap : ℕ) (top : Data)
    (ht : t+2 ≤ cap)
    (hc : ∀ i < t, (downBill cl route t top i).valid ∧ (downBill cl route t top i).peak ≤ cap) :
    ((descend cl).run route (t,top)).OK (history cl route t top t)
      (150*(t+1)^2+∑ i ∈ range t, (downBill cl route t top i).work) cap := by
  let arg : (Start cl).T := (t,top)
  have hrow (i : ℕ) (hi : i<t) :
      ((lower cl).run route (arg,i,history cl route t top i)).OK (history cl route t top (i+1))
        (90*(t+2)+(downBill cl route t top i).work) cap := by
    let H := history cl route t top i
    let B := downBill cl route t top i
    let x : (Desc cl).T := (arg,i,H)
    have hget : (request.run route x).OK ((t-i,t-i-1),down cl route t top i) 38 cap := by
      have hh : H.look i (Tape.empty _) = down cl route t top i := history_at cl route t top i i (le_refl i)
      refine ⟨?_,?_,?_,?_⟩ <;> simp [request,rank,index,old,get,fst,snd,op,x,arg,
        Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,Ty.blank,hh]
      omega
    have hB : B.OK B.val B.work cap := ⟨rfl,le_rfl,(hc i hi).2,(hc i hi).1⟩
    have hb := seq route hget (g:=.call) (hB.pay (t:=1) (Nat.zero_le cap))
    have hh : (old.run route x).OK H 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [old,snd,x,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    have hpush := push_ok (a:=Bank cl) route H B.val cap (by dsimp [H]; rw [history_len]; omega)
    exact (seq route (pair route hh hb) hpush).mono (by dsimp [H,B]; rw [history_len]; omega) le_rfl
  have hsteps := Bill.native_steps_ok (v:=history cl route t top)
    (f:=fun i s => (lower cl).run route (arg,i,s)) _ t cap (by omega) hrow
  have hs : ((seed cl).run route arg).OK (history cl route t top 0) 13 cap := by
    have hb (i : ℕ) (_ : i < 1) : ((snd (.atom .fst) : Code false (PortB cl) (p (Start cl) w) (Bank cl)).run
        route (arg,i)).OK top 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,arg,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    have ht' := Bill.tab_ok (fun _ => 3) 1 cap (Bank cl).blank (by omega) hb
    exact ((Bill.word_ok (show 1 ≤ cap by omega)).pass ht' |>.pay (t:=1) (Nat.zero_le cap)).mono (by decide) le_rfl
  have hloop := ((Bill.one_ok t cap).pass (f:=fun n => ((seed cl).run route arg).pass
    (fun y => Bill.steps y (fun i s => (lower cl).run route (arg,i,s)) n)) (hs.pass hsteps)).pay (t:=1) (Nat.zero_le cap)
  apply hloop.mono _ le_rfl
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  ring_nf
  omega

def firstUp (cl : Paint) : Code false (PortB cl) (Asc cl) (Acc cl) :=
  .fork (.atom .cone) (get (.atom .snd) (.atom .fst))

def rindex {cl : Paint} : Code false (PortB cl) (Rise cl) w := fst (.atom .snd)
def high {cl : Paint} : Code false (PortB cl) (Rise cl) w := op .add rindex (.atom (.lit 1))
def middle {cl : Paint} : Code false (PortB cl) (Rise cl) w := fst (.atom .fst)
def inputs (cl : Paint) : Code false (PortB cl) (Rise cl) (MiddleGradeInjectionRAM.Input cl) :=
  let saved := get (snd (.atom .fst)) (op .sub middle high)
  let acc : Code false (PortB cl) (Rise cl) (Acc cl) := snd (.atom .snd)
  .fork (.fork middle rindex) (.fork (fst acc) (.fork (snd acc) saved))

/-- The ascending loop fetches the raw result saved for the target grade. -/
def ascend (cl : Paint) : Code false (PortB cl) (Asc cl) (Acc cl) :=
  .loop (.atom .fst) (firstUp cl) (.comp (inputs cl) (advance cl))

/-- Both directions of the packed traversal, before complement and final gauge. -/
def traversal (cl : Paint) : Code false (PortB cl) (Start cl) (Acc cl) :=
  .comp (.fork (.atom .fst) (descend cl)) (ascend cl)

def up (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (top : Data) : ℕ → Data
  | 0 => down cl route t top t
  | r+1 => addBank (coefficient t (r+1)) (route ((r,r+1),up cl route t top r)).val
      (down cl route t top (t-(r+1)))

def upBill (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (top : Data) (r : ℕ) :=
  route ((r,r+1), up cl route t top r)

/-- Price the physical occupied bank at the ascending destination grade,
including the field generation of its falling-factorial coefficient. -/
def injectionWork (t W V r : ℕ) :=
  150*(W+1)*((2*t).choose (r+1)+1)*(V+1)+14*(t-r+1)+180

theorem ascend_ok (cl : Paint) (route : Handler (PortB cl)) (t W V cap : ℕ) (top : Data)
    (ht : t+2 ≤ cap)
    (hcap : ∀ r < t, t+r+W+(2*t).choose (r+1)+V+2 ≤ cap)
    (hc : ∀ r < t, (upBill cl route t top r).valid ∧ (upBill cl route t top r).peak ≤ cap ∧
      Rectangular W ((2*t).choose (r+1)) V (upBill cl route t top r).val) :
    ((ascend cl).run route (t,history cl route t top t)).OK (coefficient t t,up cl route t top t)
      (18 + ∑ r ∈ range t, ((upBill cl route t top r).work + injectionWork t W V r)) cap := by
  let H := history cl route t top t
  let arg : (Asc cl).T := (t,H)
  let state (r : ℕ) := (coefficient t r, up cl route t top r)
  let body := (Code.comp (inputs cl) (advance cl)).run route
  have hr (r : ℕ) (hr : r < t) : (body (arg,r,state r)).OK (state (r+1))
      ((upBill cl route t top r).work + injectionWork t W V r - 1) cap := by
    have saved : H.look (t-(r+1)) (Tape.empty _) = down cl route t top (t-(r+1)) :=
      history_at cl route t top t (t-(r+1)) (Nat.sub_le ..)
    have hx : ((inputs cl).run route (arg,r,state r)).OK
        ((t,r),coefficient t r,up cl route t top r,down cl route t top (t-(r+1))) 48 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [inputs,rindex,middle,high,op,get,fst,snd,arg,state,
        Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,Ty.blank,saved]
      omega
    have ha := advance_ok cl route t r W ((2*t).choose (r+1)) V cap (up cl route t top r)
      (down cl route t top (t-(r+1))) (hcap r hr) (hc r hr).1 (hc r hr).2.1 (hc r hr).2.2
    exact (seq route hx ha).mono (by dsimp [upBill,injectionWork]; omega) le_rfl
  have hs : ((firstUp cl).run route arg).OK (state 0) 8 cap := by
    have h := history_at cl route t top t t (le_refl _)
    refine ⟨?_,?_,?_,?_⟩ <;> simp [firstUp,state,arg,H,up,get,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass,Ty.blank]
    simpa [Tape.look] using h
  have hsteps := Bill.native_steps_ok (v:=state) (f:=fun r s => body (arg,r,s)) _ t cap (by omega) hr
  have hfull := ((Bill.one_ok t cap).pass (f:=fun n => ((firstUp cl).run route arg).pass
    (fun z => Bill.steps z (fun r s => body (arg,r,s)) n)) (hs.pass hsteps)).pay (t:=1) (Nat.zero_le cap)
  apply hfull.mono _ le_rfl
  have equiv (r : ℕ) : (upBill cl route t top r).work+injectionWork t W V r-1+1 =
      (upBill cl route t top r).work+injectionWork t W V r := by dsimp [injectionWork]; omega
  simp only [equiv]
  omega

/-- A fixed open RAM visits every descending and ascending boundary once.
The main sum contains exactly the bills of those calls on the banks reached
during execution. The quadratic term accounts for preserving references
to the raw descending results. -/
theorem traversal_ok (cl : Paint) (route : Handler (PortB cl)) (t W V cap : ℕ) (top : Data)
    (ht : t+2 ≤ cap) (hcap : ∀ r < t, t+r+W+(2*t).choose (r+1)+V+2 ≤ cap)
    (hd : ∀ i < t, (downBill cl route t top i).valid ∧ (downBill cl route t top i).peak ≤ cap)
    (hu : ∀ r < t, (upBill cl route t top r).valid ∧ (upBill cl route t top r).peak ≤ cap ∧
      Rectangular W ((2*t).choose (r+1)) V (upBill cl route t top r).val) :
    ((traversal cl).run route (t,top)).OK (coefficient t t,up cl route t top t)
      (150*(t+1)^2+22+∑ r ∈ range t,
        ((downBill cl route t top r).work+(upBill cl route t top r).work+injectionWork t W V r)) cap := by
  have hdown := descend_ok cl route t cap top ht hd
  have args := pair route (f:=(.atom .fst : Code false (PortB cl) (Start cl) w)) (x:=(t,top))
    (Bill.one_ok t cap) hdown
  have hdone := seq route args (ascend_ok cl route t W V cap top ht hcap hu)
  apply hdone.mono _ le_rfl
  simp only [sum_add_distrib]
  omega

/-- The size-dependent injection term is charged to occupied grade rows.
The residual quadratic term includes all conversions of grade gaps to field integers. -/
theorem injectionWork_sum (t W V : ℕ) :
    (∑ r ∈ range t, injectionWork t W V r) ≤
      150*(W+1)*(V+1)*MiddleLayer.paddedRows t+200*(t+1)^2 := by
  let K := 150*(W+1)*(V+1)
  calc
    _ ≤ ∑ r ∈ range t, (K*(2*(2*t).choose (r+1)) + (14*(t+1)+180)) := by
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      have hp := Nat.choose_pos (show r+1 ≤ 2*t by omega)
      have hC := Nat.mul_le_mul_left K (show (2*t).choose (r+1)+1 ≤ 2*(2*t).choose (r+1) by omega)
      have hsub := Nat.sub_le t r
      dsimp [injectionWork,K] at hC ⊢
      nlinarith only [hC,hsub]
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,
        MiddleLayer.paddedRows,K]
      ring_nf
      omega

/-- Total work in the actual full loop, expressed using only the two sets of
actual boundary calls, the occupied row ledger, and the indexing overhead. -/
theorem traversal_work (cl : Paint) (route : Handler (PortB cl)) (t W V cap : ℕ) (top : Data)
    (ht : t+2 ≤ cap) (hcap : ∀ r < t, t+r+W+(2*t).choose (r+1)+V+2 ≤ cap)
    (hd : ∀ i < t, (downBill cl route t top i).valid ∧ (downBill cl route t top i).peak ≤ cap)
    (hu : ∀ r < t, (upBill cl route t top r).valid ∧ (upBill cl route t top r).peak ≤ cap ∧
      Rectangular W ((2*t).choose (r+1)) V (upBill cl route t top r).val) :
    ((traversal cl).run route (t,top)).work ≤
      150*(W+1)*(V+1)*MiddleLayer.paddedRows t+350*(t+1)^2+22+
        ∑ r ∈ range t, ((downBill cl route t top r).work+(upBill cl route t top r).work) := by
  have h := (traversal_ok cl route t W V cap top ht hcap hd hu).time
  simp only [sum_add_distrib] at h ⊢
  have hinj := injectionWork_sum t W V
  omega

end
end AdaptiveDFT.MiddleGradeTraversalRAM


