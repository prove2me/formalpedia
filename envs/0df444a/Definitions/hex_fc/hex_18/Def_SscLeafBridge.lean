-- Prove2me | Definitions.hex_fc.hex_18.Def_SscLeafBridge
-- name    : SscLeafBridge
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:13.039483+00:00
-- url     : https://prove2.me/theorems/fc189401-007b-5008-b6c7-29fc3cdf616b
-- title:
--   Native leaf call setup
-- statement:
--   Install a leaf request in the compiled entry-evaluation machine and preserve the suspended caller.

import Definitions.hex_37.hex_9c.Def_SscCallFields
import Definitions.hex_c1.hex_ac.Def_SscReturnStack
import Definitions.hex_4b.hex_99.Def_SscDirectoryFrame
import Definitions.hex_e1.hex_cb.Def_SscLeafMachine

namespace Ssc.D1.LeafBridge

open WordCode WordFunction FrameExpr WordProcedure StackCode StackCode.Workflow

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

abbrev Base := 3+LeafInstall.Size
def visiblePort := visible 3 LeafInstall.Size
def privateBank := scratch 3 LeafInstall.Size
def args : Fin 2 → Fin Base := fun j=>visiblePort j.castSucc
def locals : Fin 6 ↪ Fin 32 := ⟨![0,30,8,9,10,11],by decide⟩
def targets := (locals.trans LeafInstall.outer).trans privateBank

def free (i j) : args j≠targets i := separate _ _

noncomputable def arguments : Fin 6 → Expr 2 :=
  let env := FrameExpr.argument (0:Fin 2)
  let req := ReturnStack.payload (FrameExpr.argument (1:Fin 2))
  ![ofRoutine (DirectoryFrame.flatten (first req).code),atField env 6,atField env 0,atField env 1,FrameExpr.rest req,atField env 5]

def answer : Expr 2 := ReturnStack.encoded 2 (FrameExpr.argument (1:Fin 2)) (ReturnStack.tail (FrameExpr.argument (0:Fin 2)))

noncomputable def work := max answer.code.width (Finset.univ.sup (fun i=>(arguments i).code.width))
noncomputable abbrev Size := Base+work
theorem ready (i : Fin 6) : (arguments i).code.width≤work :=
  (Finset.le_sup (f:=fun i=>(arguments i).code.width) (Finset.mem_univ i)).trans (le_max_right ..)

theorem answerFits : answer.code.width≤work := le_max_left ..
attribute [local irreducible] work

noncomputable def setup := CallFields.many (fun j=>(arguments j).code) ready targets args (List.finRange 6)
noncomputable def inner := privateBank.trans (visible Base work)
noncomputable def port := visiblePort.trans (visible Base work)

noncomputable def closeCmd : WordProcedure.Command Base work :=
  (WordProcedure.call (answer.code.op.place (Fin.castLEEmb answerFits)) (visiblePort 1)
    ![visiblePort 1,privateBank (LeafInstall.outer 31)]).thenDo (bitAt (visiblePort 2) false)

noncomputable def clear := Wipe.except ((List.finRange 3).map port)

noncomputable def finish := Block.seq closeCmd.code clear

noncomputable def machine {q} (M : Machine q) := window inner setup.code (LeafMachine.routine M) finish

noncomputable def bank (ctx state tag : List Bool) := initial work (initial LeafInstall.Size (![ctx,state,tag] : Store 3))

theorem fits {B : ℕ} {ctx state tag : List Bool} (c : ctx.length≤B) (r : state.length≤B) (t : tag.length≤B) :
    Resources.Fits (bank ctx state tag) B := by
  have base : Resources.Fits (initial LeafInstall.Size (![ctx,state,tag] : Store 3)) B := by
    intro j
    refine Fin.addCases (m:=3) (n:=LeafInstall.Size) (fun i=>?_) (fun i=>?_) j
    · rw [show Fin.castAdd LeafInstall.Size i=visiblePort i from rfl,show visiblePort=visible 3 LeafInstall.Size from rfl,initialInput]
      fin_cases i <;> assumption
    · exact (show (initial LeafInstall.Size (![ctx,state,tag]:Store 3) (scratch 3 LeafInstall.Size i)).length≤B by rw [initialScratch]; simp)
  intro j
  refine Fin.addCases (m:=Base) (n:=work) (fun i=>?_) (fun i=>?_) j
  · change (initial work _ (visible Base work i)).length≤B; rw [initialInput]; exact base i
  · change (initial work _ (scratch Base work i)).length≤B; rw [initialScratch]; simp

theorem setupFields (ctx raw tag : List Bool) (i : Fin 6) :
    setup.code.proc.result (bank ctx raw tag) (inner (LeafInstall.outer (locals i)))=(arguments i).value ![ctx,raw] := by
  have data := congrFun (setup.result (bank ctx raw tag)) (targets i)
  have base : bank ctx raw tag ∘ visible Base work=initial LeafInstall.Size (![ctx,raw,tag] : Store 3) := funext (initialInput _)
  rw [base] at data
  have inputs : initial LeafInstall.Size (![ctx,raw,tag] : Store 3) ∘ args= ![ctx,raw] := by
    funext j; change initial _ _ (visible 3 LeafInstall.Size j.castSucc)=_; rw [initialInput]; fin_cases j <;> rfl
  have field := CallFields.fields (fun j=>(arguments j).code) ready targets args free (List.finRange 6)
    (initial LeafInstall.Size (![ctx,raw,tag] : Store 3)) i
  rw [if_pos (List.mem_finRange i),inputs] at field
  exact data.trans field

theorem keep (ctx raw tag : List Bool) (i : Fin 3) :
    setup.code.proc.result (bank ctx raw tag) (port i)= (![ctx,raw,tag] : Store 3) i := by
  have data := congrFun (setup.result (bank ctx raw tag)) (visiblePort i)
  have base : bank ctx raw tag ∘ visible Base work=initial LeafInstall.Size (![ctx,raw,tag] : Store 3) := funext (initialInput _)
  rw [base] at data
  exact data.trans ((CallFields.outside (fun j=>(arguments j).code) ready targets args (List.finRange 6) _ (visiblePort i)
    (fun _=>separate _ _)).trans (initialInput _ i))

end Ssc.D1.LeafBridge


