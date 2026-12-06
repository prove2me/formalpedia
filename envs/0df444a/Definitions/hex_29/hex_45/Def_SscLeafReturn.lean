-- Prove2me | Definitions.hex_29.hex_45.Def_SscLeafReturn
-- name    : SscLeafReturn
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:43.355681+00:00
-- url     : https://prove2.me/theorems/2945ac57-22ce-5be0-9de7-a901ac70e26a
-- title:
--   Native leaf return
-- statement:
--   Remove leaf work registers and return the computed coefficient block to the suspended traversal with polynomial tape use.

import Definitions.hex_fc.hex_18.Def_SscLeafBridge

namespace Ssc.D1.LeafBridge

open WordCode WordFunction FrameExpr WordProcedure StackCode StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 6000
set_option maxHeartbeats 800000
attribute [local irreducible] work setup arguments

theorem bankRead (ctx raw tag : List Bool) (i : Fin 3) : bank ctx raw tag (port i)=(![ctx,raw,tag] : Store 3) i := by
  change initial work _ (visible Base work (visible 3 LeafInstall.Size i))=_
  rw [initialInput,initialInput]

theorem bankBlank (ctx raw tag : List Bool) (i : Fin Size) (h : ¬∃j,port j=i) : bank ctx raw tag i=[] := by
  revert h
  refine Fin.addCases (m:=Base) (n:=work) (fun x=>?_) (fun j _=>initialScratch _ j) i
  refine Fin.addCases (m:=3) (n:=LeafInstall.Size) (fun j h=>False.elim (h ⟨j,rfl⟩)) (fun j _=>?_) x
  change initial work _ (visible Base work (scratch 3 LeafInstall.Size j))=[]
  rw [initialInput,initialScratch]

theorem disjoint (j i) : port j≠inner i := (visible Base work).injective.ne (separate j i)

def outState (raw ans : List Bool) := ReturnStack.completeLeaf raw ans

theorem finished (ctx raw tag : List Bool) (out : Store LeafInstall.Size) :
    let s := bank ctx raw tag
    let pre := setup.code.proc.result s
    let returned := Allocation.overlay inner pre out
    finish.proc.result returned=bank ctx (outState raw (out (LeafInstall.outer 31))) [false] := by
  intro s pre returned
  let ans := out (LeafInstall.outer 31)
  let next := outState raw ans
  let old := returned ∘ visible Base work
  have saved (i : Fin 3) : old (visiblePort i)=(![ctx,raw,tag] : Store 3) i :=
    (Allocation.away inner pre out (port i) (by rintro ⟨j,eq⟩; exact disjoint i j eq.symm)).trans (keep ctx raw tag i)
  have result : old (privateBank (LeafInstall.outer 31))=ans := by
    change Allocation.overlay inner pre out (inner (LeafInstall.outer 31))=out (LeafInstall.outer 31)
    exact Allocation.atPort inner pre out _
  have args : old ∘ (![visiblePort 1,privateBank (LeafInstall.outer 31)] : Fin 2 → Fin Base)= ![raw,ans] := by
    funext j; fin_cases j
    · exact saved 1
    · exact result
  have eval : (answer.code.op.eval ![raw,ans])=next := answer.code.runs _
  have vis := closeCmd.result returned
  change _=closeCmd.eval old at vis
  have values (i : Fin 3) :
      closeCmd.code.proc.result returned (port i)=(![ctx,next,[false]] : Store 3) i := by
    have atPort := congrFun vis (visiblePort i)
    change _=closeCmd.eval old (visiblePort i) at atPort
    simp only [closeCmd,then_eval,call_eval,Operation.place,bitAt_eval,args,eval] at atPort
    fin_cases i
    · exact atPort.trans (saved 0)
    · exact atPort
    · exact atPort
  funext i
  change clear.proc.result (closeCmd.code.proc.result returned) i=bank ctx next [false] i
  rw [clear,Wipe.result]
  by_cases present : ∃j,port j=i
  · obtain ⟨j,rfl⟩ := present
    rw [if_pos (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩),bankRead]
    exact values j
  · rw [if_neg (by rintro h; obtain ⟨j,_,eq⟩ := List.mem_map.mp h; exact present ⟨j,eq⟩),bankBlank _ _ _ _ present]

theorem run {q} (M : Machine q) (d : ℕ) : ∃D,∀ (ctx raw tag ans : List Bool) (B W : ℕ),
    2≤B → ctx.length≤B → raw.length≤B → tag.length≤B →
    (∀H,B≤H → 2≤H → Resources.Fits (setup.code.proc.result (bank ctx raw tag) ∘ inner) H →
      ∃t o,t≤H^d*2^W ∧ (LeafMachine.routine M).Returns (H^d)
        (ListRegisterProgram.wordStore (setup.code.proc.result (bank ctx raw tag) ∘ inner)) t
        (ListRegisterProgram.wordStore o) ∧ o (LeafInstall.outer 31)=ans) →
    ∃t≤B^D*2^W,(machine M).Returns (B^D) (ListRegisterProgram.wordStore (bank ctx raw tag)) t
      (ListRegisterProgram.wordStore (bank ctx (outState raw ans) [false])) := by
  have poly : Resources.Poly finish := Resources.poly_seq closeCmd.polynomial (Wipe.polynomial _)
  obtain ⟨D,run⟩ := windowRun inner setup.code (LeafMachine.routine M) finish setup.polynomial poly d
  refine ⟨D,?_⟩
  intro ctx raw tag ans B W large c r t call
  obtain ⟨n,o,price,tr,ok⟩ := run (W:=W) (bank ctx raw tag) (fun z=>z (LeafInstall.outer 31)=ans) large (fits c r t) call
  rw [finished ctx raw tag o,ok] at tr
  exact ⟨n,price,tr⟩

end Ssc.D1.LeafBridge


