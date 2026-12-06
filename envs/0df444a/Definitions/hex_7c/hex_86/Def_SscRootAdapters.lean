-- Prove2me | Definitions.hex_7c.hex_86.Def_SscRootAdapters
-- name    : SscRootAdapters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:26.418618+00:00
-- url     : https://prove2.me/theorems/7c86cd38-de07-5258-a9e3-b6f0908a1561
-- title:
--   Entry and exit instructions
-- statement:
--   Set up and clear the registers surrounding the recursive traversal.

import Definitions.hex_b7.hex_4a.Def_SscRootControl
import Definitions.hex_a9.hex_86.Def_SscStaticRegisters

namespace Ssc.D1.RootAdapters

open WordCode WordFunction WordProcedure StackCode StackCode.Workflow

variable (C switch : ℕ)

noncomputable def params := RootControl.parameters C switch
noncomputable def first := RootControl.start
noncomputable def final_ := RootControl.finish
attribute [local irreducible] params first final_

noncomputable def width := max (params C switch).width (max first.width final_.width)
theorem wP : (params C switch).width≤width C switch := le_max_left .. 
theorem wS : first.width≤width C switch := (le_max_left ..).trans (le_max_right (params C switch).width _)
theorem wF : final_.width≤width C switch := (le_max_right ..).trans (le_max_right (params C switch).width _)

noncomputable def prepare : Command 3 (width C switch) :=
  (call (first.op.place (Fin.castLEEmb (wS C switch))) 1 ![0]).thenDo <|
    (bitAt 2 false).thenDo (call ((params C switch).op.place (Fin.castLEEmb (wP C switch))) 0 ![0])

noncomputable def finish : Command 3 (width C switch) :=
  (call (final_.op.place (Fin.castLEEmb (wF C switch))) 0 ![0,1]).thenDo ((clearAt 1).thenDo (clearAt 2))

def boot (raw : List Bool) := ReturnStack.state 0 (packed (NodeFrame.initial (RootControl.startNode raw))) []
def context (raw : List Bool) := packed (RootControl.config C switch raw).fields

set_option maxRecDepth 7000

theorem initialized (raw : List Bool) :
    (prepare C switch).eval ![raw,[],[]]= ![context C switch raw,boot raw,[false]] := by
  let s : Store 3 := ![raw,[],[]]
  have args (a : Store 3) : a ∘ (![0]:Fin 1→Fin 3)= ![a 0] := by funext i; fin_cases i; rfl
  have firstval : first.op.eval ![raw]=boot raw := first.runs _
  have ctxval : (params C switch).op.eval ![raw]=context C switch raw := (params C switch).runs _
  simp only [prepare,then_eval,call_eval,bitAt_eval,Operation.place,args]
  change Function.update (Function.update (Function.update s 1 (first.op.eval ![raw])) 2 [false]) 0
    ((params C switch).op.eval ![raw])=_
  rw [firstval,ctxval]; funext i; fin_cases i <;> rfl

theorem projected (ctx raw : List Bool) :
    (finish C switch).eval ![ctx,raw,[]]= ![RootControl.output ctx raw,[],[]] := by
  let s : Store 3 := ![ctx,raw,[]]
  have arg : s ∘ (![0,1]:Fin 2→Fin 3)= ![ctx,raw] := by funext i; fin_cases i <;> rfl
  have word : final_.op.eval ![ctx,raw]=RootControl.output ctx raw := final_.runs _
  change (finish C switch).eval s=_
  simp only [finish,then_eval,call_eval,clearAt_eval,Operation.place,arg,word]
  funext i; fin_cases i <;> rfl

end Ssc.D1.RootAdapters


