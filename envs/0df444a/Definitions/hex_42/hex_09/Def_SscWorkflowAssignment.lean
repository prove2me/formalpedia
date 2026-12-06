-- Prove2me | Definitions.hex_42.hex_09.Def_SscWorkflowAssignment
-- name    : SscWorkflowAssignment
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:32.087534+00:00
-- url     : https://prove2.me/theorems/42090cf9-3779-5219-b814-a7d4d17a17a2
-- title:
--   A binary loop with a separately timed callback
-- statement:
--   The loop alternates an arbitrary finite machine routine with a compiled binary increment and tests its overflow bit.

import Definitions.hex_18.hex_2c.Def_SscWorkflowSequence
import Definitions.hex_b7.hex_78.Def_SscWordVisit

namespace Ssc.StackCode.Workflow.Assignment

open WordCode WordCode.Resources OAI.Algorithms.SubexponentialSAT

def advance {v} (e : WordVisit.Slots v) := Allocation.place e WordCounter.program

def parts {v} (e : WordVisit.Slots v) (body : Routine (v+3)) : Bool→Routine (v+3)
  | false => body
  | true => word (advance e).proc

def go {v} (e : WordVisit.Slots v) : Bool→Route (v+3) Bool
  | false => .go (some true)
  | true => .test (ListRegisterProgram.port (e 3)) none (some false) (some false)

def routine {v} (e : WordVisit.Slots v) (body : Routine (v+3)) := linked (parts e body) (go e) false

theorem cost {v} (e : WordVisit.Slots v) : ∃ d : ℕ, ∀ B s, 2≤B → Fits s B → (advance e).proc.bound s≤B^d := by
  obtain ⟨p,h⟩ := Allocation.polynomial e WordCounter.polynomial
  obtain ⟨d,hd⟩ := p.power
  exact ⟨d,fun B s good fit=>(h B s good fit).1.trans (hd B good)⟩

theorem nextWord {v} (e : WordVisit.Slots v) (s : Store v) :
    let x := s (e 0)
    let t := (advance e).proc.result s
    (t (e 0)).length=x.length ∧
    (if bitsValue x+1=2^x.length then t (e 3)=[] ∧ bitsValue (t (e 0))=0
     else t (e 3)=[true] ∧ bitsValue (t (e 0))=bitsValue x+1) :=
  WordVisit.progress e Block.skip s rfl

theorem exits {v} (e : WordVisit.Slots v) (s : Store v) (h : s (e 3)=[]) :
    ((go e true).select (ListRegisterProgram.wordStore s))=none := by
  simp [go,Route.select,h]

theorem again {v} (e : WordVisit.Slots v) (s : Store v) (h : s (e 3)=[true]) :
    ((go e true).select (ListRegisterProgram.wordStore s))=some false := by
  simp [go,Route.select,h]

end Ssc.StackCode.Workflow.Assignment


