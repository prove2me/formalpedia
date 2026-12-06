-- Prove2me | Definitions.hex_bd.hex_c3.Def_SscWordCode
-- name    : SscWordCode
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:25.601775+00:00
-- url     : https://prove2.me/theorems/bdc3a8ee-4e59-5690-9833-edaf9ed11cc6
-- title:
--   Finite verified procedures on Boolean words
-- statement:
--   Conditionals, updates and loops have actual executions in the finite bit program compiled from the procedure.

import Definitions.hex_1b.hex_ff.Def_SscWordRegisters
import Definitions.hex_ac.hex_73.Def_SscBitControl

namespace Ssc.WordCode

open OAI.Algorithms.SubexponentialSAT

abbrev Store (v : ℕ) := Fin v → List Bool
abbrev Flags := Fin 2 → Bool
abbrev Command (v : ℕ) := StructuredCalls.Cmd 2 (v+3)
abbrev asState {v : ℕ} (r : Flags) (s : Store v) : StructuredCalls.State 2 (v+3) :=
  ⟨r,ListRegisterProgram.wordStore s⟩

/-- Every procedure comes with a finite instruction table via the structured compiler.
The specification bounds an actual execution for every initial flag valuation. -/
structure Proc (v : ℕ) where
  code : Command v
  result : Store v → Store v
  bound : Store v → ℕ
  run (s : Store v) (r : Flags) : ∃ n ≤ bound s, ∃ f : Flags,
    StructuredCalls.Eval code n (asState r s) (asState f (result s))

namespace Proc

private abbrev LR := ListRegisterProgram.State
open ListRegisterProgram (Op)

def skip {v : ℕ} : Proc v where
  code := .base .skip
  result := id
  bound := fun _ => 0
  run s r := ⟨0,le_rfl,r,.base (.skip _)⟩

def wordOp {v : ℕ} (op : Op v) : Proc v where
  code := .call op.program
  result := fun s => (op.eval ⟨fun _=>false,s⟩).words
  bound := fun s => op.time ⟨fun _=>false,s⟩
  run s r := by
    have tr := op.call_eval (⟨r,s⟩ : LR v)
    cases op <;> exact ⟨_,le_rfl,_,tr⟩

def thenDo {v : ℕ} (a b : Proc v) : Proc v where
  code := .seq a.code b.code
  result := fun s => b.result (a.result s)
  bound := fun s => a.bound s + b.bound (a.result s)
  run s r := by
    obtain ⟨n,hn,m,one⟩ := a.run s r
    obtain ⟨v,hv,f,two⟩ := b.run (a.result s) m
    exact ⟨n+v,Nat.add_le_add hn hv,f,.seq one two⟩

def push {v : ℕ} (i : Fin v) (x : Bool) : Proc v where
  code := .base (.seq (.atom (.set 0 x)) (.atom (.push (ListRegisterProgram.port i) 0)))
  result s := Function.update s i (x::s i)
  bound _ := 2
  run s r := by
    let a := asState r s
    let set : StructuredProgram.Atom 2 (v+3) := .set 0 x
    let put : StructuredProgram.Atom 2 (v+3) := .push (ListRegisterProgram.port i) 0
    have tr := StructuredProgram.Eval.seq (StructuredProgram.Eval.atom set a)
      (StructuredProgram.Eval.atom put (set.eval a))
    refine ⟨2,le_rfl,Function.update r 0 x,.base ?_⟩
    simpa [a,set,put,asState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,StructuredProgram.State.withPC,BitProgram.execInstr,
      ListRegisterProgram.wordStore_update] using tr

def choose {v : ℕ} (w : List Bool) (empty zero one : Proc v) : Proc v :=
  match w with | [] => empty | false::_ => zero | true::_ => one

/-- Inspecting a word preserves it. The empty, false-head and true-head cases can call
different subroutines and then rejoin on the same stack store. -/
def branch {v : ℕ} (i : Fin v) (e z o : Proc v) : Proc v where
  code := .seq (.call (ListRegisterProgram.headProgram i)) (.ite 1 (.ite 0 o.code z.code) e.code)
  result s := (choose (s i) e z o).result s
  bound s := (choose (s i) e z o).bound s+4
  run s r := by
    let r' := BitProgram.readRegs r 0 1 (s i).head?
    have first : StructuredCalls.Eval (.call (ListRegisterProgram.headProgram i)) 2 (asState r s) (asState r' s) :=
      .call _ (ListRegisterProgram.head_run i r s)
    cases h : s i with
    | nil =>
      obtain ⟨n,hn,f,rt⟩ := e.run s r'
      have pres : r' 1=false := by simp [r',h,BitProgram.readRegs]
      exact ⟨2+(n+1),by simp [h,choose]; omega,f,.seq first (.ite_false pres rt)⟩
    | cons b xs =>
      have pres : r' 1=true := by simp [r',h,BitProgram.readRegs]
      have value : r' 0=b := by simp [r',h,BitProgram.readRegs]
      cases b with
      | false =>
        obtain ⟨n,hn,f,rt⟩ := z.run s r'
        exact ⟨2+(n+1+1),by simp [h,choose]; omega,f,.seq first (.ite_true pres (.ite_false value rt))⟩
      | true =>
        obtain ⟨n,hn,f,rt⟩ := o.run s r'
        exact ⟨2+(n+1+1),by simp [h,choose]; omega,f,.seq first (.ite_true pres (.ite_true value rt))⟩

/-- A loop tests the designated stack at every iteration. Fuel is used only in the
mathematical specification. The actual finite program branches on the head inspection. -/
def loopResult {v : ℕ} (i : Fin v) (step : Proc v) : ℕ → Store v → Store v
  | 0,s => s
  | n+1,s => if (s i).isEmpty then s else loopResult i step n (step.result s)

def loopBound {v : ℕ} (i : Fin v) (step : Proc v) : ℕ → Store v → ℕ
  | 0,_ => 1
  | n+1,s => if (s i).isEmpty then 1 else step.bound s + 3 + loopBound i step n (step.result s)

def whileNonempty {v : ℕ} (i : Fin v) (step : Proc v) (measure : Store v → ℕ)
    (decreases : ∀ s, s i≠[] → measure (step.result s)<measure s) : Proc v := by
  let head : Command v := .call (ListRegisterProgram.headProgram i)
  let block : Command v := .while 1 (.seq step.code head)
  let inspect := fun (s : Store v) (r : Flags) => BitProgram.readRegs r 0 1 (s i).head?
  have readHead (s : Store v) (r : Flags) : StructuredCalls.Eval head 2 (asState r s) (asState (inspect s r) s) :=
    .call _ (ListRegisterProgram.head_run i r s)
  have aux (n : ℕ) (s : Store v) (r : Flags) (limited : measure s≤n) :
      ∃ m ≤ loopBound i step n s, ∃ f : Flags,
      StructuredCalls.Eval block m (asState (inspect s r) s) (asState f (loopResult i step n s)) := by
    induction n generalizing s r with
    | zero =>
      have emp : s i=[] := by
        by_contra hn
        have := decreases s hn
        omega
      refine ⟨1,le_rfl,inspect s r,.while_false ?_⟩
      simp [asState,inspect,emp,BitProgram.readRegs]
    | succ n ih =>
      by_cases he : s i=[]
      · have h : (asState (inspect s r) s).regs 1=false := by simp [asState,inspect,he,BitProgram.readRegs]
        exact ⟨1,by simp [loopBound,he],inspect s r,by simpa [loopResult,he] using
          (StructuredCalls.Eval.while_false (body := .seq step.code head) h)⟩
      · have hn : (s i).isEmpty=false := by simpa using he
        have present : (asState (inspect s r) s).regs 1=true := by simp [asState,inspect,BitProgram.readRegs,he]
        obtain ⟨a,ha,mid,execute⟩ := step.run s (inspect s r)
        have dec := decreases s he
        obtain ⟨b,hb,f,again⟩ := ih (step.result s) mid (by omega)
        have rt := StructuredCalls.Eval.while_true present (.seq execute (readHead (step.result s) mid)) again
        refine ⟨a+2+b+1,?_,f,?_⟩
        · simp [loopBound,hn]; omega
        · simpa [loopResult,hn] using rt
  refine ⟨.seq head block,fun s => loopResult i step (measure s) s,
    fun s => 2+loopBound i step (measure s) s,?_⟩
  intro s r
  obtain ⟨m,hm,f,body⟩ := aux (measure s) s r le_rfl
  exact ⟨2+m,by omega,f,.seq (readHead s r) body⟩

end Proc
end Ssc.WordCode


