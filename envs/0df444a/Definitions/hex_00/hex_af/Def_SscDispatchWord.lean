-- Prove2me | Definitions.hex_00.hex_af.Def_SscDispatchWord
-- name    : SscDispatchWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:40.352853+00:00
-- url     : https://prove2.me/theorems/00af2a64-7978-5f63-9751-75689a60471a
-- title:
--   Two public output registers
-- statement:
--   Run a polynomial word operation, write the next word and its dispatch flag, and clear private registers.

import Definitions.hex_c1.hex_ac.Def_SscReturnStack
import Definitions.hex_85.hex_19.Def_SscWorkflowBracket

namespace Ssc.StackCode.DispatchWord

open WordCode WordCode.Resources WordCode.WordProcedure WordCode.WordFunction Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

variable {f : Store 2 → List Bool} (F : WordFunction.Routine f)

opaque route : WordFunction.Routine (fun s : Store 1=>ReturnStack.flag (s 0)) :=
  (ReturnStack.branchFlag (FrameExpr.argument (0:Fin 1))).code.convert (ReturnStack.branchValue _)
def work (reserve : ℕ) := max reserve (max F.width route.width)
abbrev width (reserve : ℕ) := 3+work F reserve

def step (reserve : ℕ) : Command 3 (work F reserve) :=
  let left := (le_max_left F.width route.width).trans (Nat.le_max_right reserve _)
  let right := (le_max_right F.width route.width).trans (Nat.le_max_right reserve _)
  (call (F.op.place (Fin.castLEEmb left)) 1 ![0,1]).thenDo
    (call (route.op.place (Fin.castLEEmb right)) 2 ![1])

def bank (reserve : ℕ) (ctx state tag : List Bool) : Store (width F reserve) :=
  initial (work F reserve) ![ctx,state,tag]

theorem stepStore (reserve : ℕ) (ctx state tag : List Bool) :
    let next := f ![ctx,state]
    (step F reserve).code.proc.result (bank F reserve ctx state tag)=bank F reserve ctx next (ReturnStack.flag next) := by
  let s := bank F reserve ctx state tag
  let x := f ![ctx,state]
  have vis : s ∘ visible 3 (work F reserve)= ![ctx,state,tag] := funext (initialInput _)
  have h := (step F reserve).result s
  rw [vis] at h
  let t : Store 3 := Function.update (![ctx,state,tag] : Store 3) 1 x
  have arg : (![ctx,state,tag] : Store 3) ∘ (![0,1] : Fin 2 → Fin 3)= ![ctx,state] := by funext i; fin_cases i <;> rfl
  have flagArg : t ∘ (![1] : Fin 1 → Fin 3)= ![x] := by funext i; fin_cases i; rfl
  have fv : route.op.eval ![x]=ReturnStack.flag x :=
    route.runs _
  have top : (step F reserve).eval ![ctx,state,tag]= ![ctx,x,ReturnStack.flag x] := by
    simp only [step,then_eval,call_eval,Operation.place]
    rw [arg,F.runs]
    change Function.update t 2 (route.op.eval (t ∘ (![1] : Fin 1 → Fin 3)))=_
    rw [flagArg,fv]; funext i; fin_cases i <;> rfl
  rw [top] at h
  change (step F reserve).code.proc.result s=initial (work F reserve) (![ctx,x,ReturnStack.flag x]:Store 3)
  funext i
  refine Fin.addCases (m:=3) (n:=work F reserve) (fun j=>?_) (fun j=>?_) i
  · change _=initial (work F reserve) _ (visible 3 (work F reserve) j)
    rw [initialInput]; exact congrFun h j
  · have small := (step F reserve).released s j
    change _≤(initial _ (![ctx,state,tag]:Store 3) (scratch 3 _ j)).length at small
    rw [initialScratch] at small
    change _=initial (work F reserve) _ (scratch 3 (work F reserve) j)
    rw [initialScratch]; exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)

def routine (reserve : ℕ) := Workflow.word (step F reserve).code.proc

theorem run (reserve : ℕ) : ∃D : ℕ,∀ (B : ℕ) (ctx state tag : List Bool),2≤B →
    ctx.length≤B → state.length≤B → tag.length≤B →
    let next := f ![ctx,state]
    ∃ t≤B^D,(routine F reserve).Returns (B^D) (ListRegisterProgram.wordStore (bank F reserve ctx state tag)) t
      (ListRegisterProgram.wordStore (bank F reserve ctx next (ReturnStack.flag next))) := by
  let cmd := step F reserve
  obtain ⟨a,measure⟩ := Bracket.measure cmd.code cmd.polynomial
  let N := Bound.size
  let cost := Bound.add (.add (.mul (.const (width F reserve+3)) (.add N (.const 1))) (Bracket.powerOf N a)) (.const 2)
  obtain ⟨D,cap⟩ := cost.power
  refine ⟨D,?_⟩
  intro B ctx state tag large contextFit stateFit tagFit
  let s := bank F reserve ctx state tag
  have fits : Fits s B := by
    intro i; refine Fin.addCases (m:=3) (n:=work F reserve) (fun j=>?_) (fun j=>?_) i
    · change (initial (work F reserve) _ (visible 3 _ j)).length≤B
      rw [initialInput]; fin_cases j <;> assumption
    · change (initial (work F reserve) _ (scratch 3 _ j)).length≤B
      rw [initialScratch]; exact Nat.zero_le _
  have bound := (measure B s large fits).1
  have space := packedSize s fits
  have upper : (width F reserve+3)*(B+1)+B^a+2≤B^D := by
    simpa only [cost,N,Bound.eval,Bracket.powerOfEval] using cap B large
  obtain ⟨t,small,execute⟩ := wordReturns cmd.code.proc s (B:=B^D) (by omega)
  rw [show cmd.code.proc.result s=bank F reserve ctx (f ![ctx,state]) (ReturnStack.flag (f ![ctx,state])) from stepStore ..] at execute
  exact ⟨t,by omega,execute⟩

end Ssc.StackCode.DispatchWord


