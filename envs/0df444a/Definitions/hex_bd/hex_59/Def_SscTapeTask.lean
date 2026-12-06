-- Prove2me | Definitions.hex_bd.hex_59.Def_SscTapeTask
-- name    : SscTapeTask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:30.290242+00:00
-- url     : https://prove2.me/theorems/bd596deb-40b9-526c-9835-c68169adc7f3
-- title:
--   Composition of physical word programs
-- statement:
--   Sequence and repeat stack programs with private scratch and obtain bounds on their actual return traces.

import Definitions.hex_a9.hex_86.Def_SscStaticRegisters
import Definitions.hex_6e.hex_70.Def_SscWordInputs

namespace Ssc.TapeTask

open WordCode WordCode.Resources WordCode.WordFunction WordCode.WordProcedure StackCode
open OAI.Algorithms.SubexponentialSAT

abbrev State := Store 3

structure Program where
  width : ℕ
  large : 3≤width
  code : Workflow.Routine (width+3)

def bank (w : ℕ) (s : State) := ListRegisterProgram.wordStore (SharedRegisters.bank w s)
def Executes (P : Program) (d B price : ℕ) (s t : State) : Prop :=
  ∃u, u+1≤B^d*price ∧ P.code.Returns (B^d) (bank P.width s) u (bank P.width t)

theorem weaken {P : Program} {a b B u v : ℕ} {s t} (h : Executes P a B u s t)
    (positive : 1≤B) (exp : a≤b) (charge : u≤v) : Executes P b B v s t := by
  obtain ⟨k,paid,trace⟩ := h
  have more := Nat.pow_le_pow_right positive exp
  exact ⟨k,paid.trans (Nat.mul_le_mul more charge),Workflow.widen _ trace more⟩

def primitive {w : ℕ} (p : Command 3 w) : Program := ⟨3+w,Nat.le_add_right ..,Workflow.word p.code.proc⟩

theorem primitiveRun {w : ℕ} (p : Command 3 w) : ∃d,∀ B (s : State),2≤B → Fits s B →
    Executes (primitive p) d B 1 s (p.eval s) := by
  obtain ⟨d,bound⟩ := StaticRegisters.run p
  refine ⟨d+1,?_⟩
  intro B s big fit
  obtain ⟨t,clock,trace⟩ := bound B s big fit
  have up : B^d≤B^(d+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have pos : 0<B^d := Nat.pow_pos (by omega)
  have dbl := Nat.mul_le_mul_left (B^d) big
  exact ⟨t,by rw [Nat.mul_one,pow_succ]; omega,Workflow.widen _ trace up⟩

def extend (P : Program) {w} (large : P.width≤w) : Program :=
  ⟨w,P.large.trans large,SharedRegisters.extend large P.code⟩

theorem extendRun (P : Program) {w} (large : P.width≤w) (d : ℕ) : ∃e,∀ {B price s t},
    2≤B → Fits s B → Executes P d B price s t → Executes (extend P large) e B price s t := by
  obtain ⟨f,phys⟩ := SharedRegisters.run P.large large P.code d
  refine ⟨max d f,?_⟩
  intro B price s t big fit h
  obtain ⟨u,paid,exec⟩ := h
  have x := phys B u s t big fit exec
  exact ⟨u,paid.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))),
    Workflow.widen _ x (Nat.pow_le_pow_right (by omega) (le_max_right ..))⟩

def sequence (P Q : Program) : Program :=
  ⟨max P.width Q.width,P.large.trans (le_max_left ..),
   Workflow.sequence (extend P (le_max_left P.width Q.width)).code (extend Q (le_max_right P.width Q.width)).code⟩

theorem sequenceRun (P Q : Program) (d e : ℕ) : ∃f,∀ {B u v s t z},2≤B → Fits s B → Fits t B →
    Executes P d B u s t → Executes Q e B v t z → Executes (sequence P Q) f B (u+v) s z := by
  obtain ⟨h,p⟩ := extendRun P (le_max_left P.width Q.width) d
  obtain ⟨k,q⟩ := extendRun Q (le_max_right P.width Q.width) e
  let K := max h k
  refine ⟨K+1,?_⟩
  intro B u v s t z big fit mid hp hq
  obtain ⟨a,pa,ra⟩ := weaken (p big fit hp) (by omega) (le_max_left h k) le_rfl
  obtain ⟨b,pb,rb⟩ := weaken (q big mid hq) (by omega) (le_max_right h k) le_rfl
  have joined := Workflow.sequenceReturns _ _ ra rb
  rw [max_self] at joined
  have bound : a+1+(b+1)≤B^K*(u+v) := by rw [Nat.mul_add]; exact Nat.add_le_add pa pb
  have grow : 2*(B^K*(u+v))≤B^(K+1)*(u+v) := by
    rw [pow_succ]; calc _ = (B^K*2)*(u+v) := by ring
                        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)
  exact ⟨_,by omega,Workflow.widen _ joined (Nat.pow_le_pow_right (by omega) (Nat.le_succ K))⟩

def flag (P : Program) := ListRegisterProgram.port (⟨2,P.large⟩ : Fin P.width)
theorem flagValue (P : Program) (s : State) : bank P.width s (flag P)=s 2 := by
  rw [bank,flag,ListRegisterProgram.wordStore_port,SharedRegisters.small _ _ (by decide : 2<3)]
  rfl

def gate (P : Program) : Unit→Workflow.Route (P.width+3) Unit := fun _=>.test (flag P) none (some ()) (some ())
def loop (P : Program) : Program :=
  ⟨P.width,P.large,Workflow.linked (fun _ : Unit=>P.code) (gate P) ()⟩

inductive Walk (P : Program) (d B : ℕ) : State→State→ℕ→Prop
  | last {s t price} (work : Executes P d B price s t) (exitFlag : t 2=[]) : Walk P d B s t price
  | next {s t z price rest} (work : Executes P d B price s t) (again : t 2≠[]) (tail : Walk P d B t z rest) :
      Walk P d B s z (price+rest)

theorem route (P : Program) (s : State) : ((gate P ()).select (bank P.width s))=if s 2=[] then none else some () := by
  change (match bank P.width s (flag P) with | []=>none | false::_=>some () | true::_=>some ())=_
  rw [flagValue]
  cases h : s 2 with
  | nil => simp [h]
  | cons b bs => cases b <;> simp [h]

theorem loopExecution {P d B s z price} (h : Walk P d B s z price) :
    ∃t≤B^d*price,Workflow.Execution (fun _ : Unit=>P.code) (gate P) (B^d) () (bank P.width s) t (bank P.width z) := by
  induction h with
  | last work finished =>
    obtain ⟨t,clock,run⟩ := work
    exact ⟨t+1,clock,.finish run (by rw [route,if_pos finished])⟩
  | next work again tail ih =>
    obtain ⟨t,clock,run⟩ := work
    obtain ⟨u,cost,rest⟩ := ih
    exact ⟨t+1+u,by rw [Nat.mul_add]; exact Nat.add_le_add clock cost,
      .next run (by rw [route,if_neg again]) rest⟩

theorem walkPositive {P d B s t price} (h : Walk P d B s t price) : 0<price := by
  have positive {s z : State} {p : ℕ} (w : Executes P d B p s z) : 0<p := by
    obtain ⟨u,paid,_⟩ := w
    cases p with
    | zero => simp at paid
    | succ p => exact Nat.zero_lt_succ _
  cases h with
  | last work _ => exact positive work
  | next work _ _ => have hp := positive work; omega

theorem repeatRun {P d B s z price} (big : 2≤B) (h : Walk P d B s z price) :
    Executes (loop P) (d+1) B price s z := by
  obtain ⟨u,time_,tr⟩ := loopExecution h
  have returned := Workflow.linkedReturns tr
  have grow : 2*(B^d*price)≤B^(d+1)*price := by
    rw [pow_succ]; calc _ = (B^d*2)*price := by ring
                        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)
  have pos := Nat.mul_pos (Nat.pow_pos (show 0<B by omega) (n:=d)) (walkPositive h)
  exact ⟨u,by omega,Workflow.widen _ returned (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))⟩

end Ssc.TapeTask


