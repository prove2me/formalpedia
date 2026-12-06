-- Prove2me | Definitions.hex_c4.hex_a0.Def_SscOriginalValue
-- name    : SscOriginalValue
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:52.385838+00:00
-- url     : https://prove2.me/theorems/c4a0bf16-cb98-5436-8ab0-2236a22753f5
-- title:
--   The original-vertex branch in a recursive leaf
-- statement:
--   The original evaluator and its precision converter use separate slots in a common 32-register bank.

import Definitions.hex_7c.hex_8d.Def_SscOriginalFetch
import Definitions.hex_ee.hex_88.Def_SscEntryEncoding
import Definitions.hex_18.hex_2c.Def_SscWorkflowSequence

namespace Ssc.D1.OriginalValue

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow

def caller : Fin 16 ↪ Fin 32 := Fin.castAddEmb 16
def fields : Fin 11 ↪ Fin 32 := ⟨![3,16,17,18,26,20,21,22,23,24,25],by decide⟩

def recode : Block 32 := seq (assign 26 19) (Allocation.place fields Repack.program)

def routine {q} (M : Machine q) : Routine 35 :=
  sequence (Workflow.place (bankMap caller) (OriginalFetch.routine M)) (Workflow.word recode.proc)

theorem poly : Poly recode := poly_seq (assign_poly _ _) (Allocation.polynomial fields Repack.polynomial)

theorem localStore (s : Store 32) :
    let t := (assign (26:Fin 32) 19).proc.result s ∘ fields
    t 0=s 3 ∧ t 1=s 16 ∧ t 2=s 17 ∧ t 3=s 18 ∧ t 4=s 19 := by
  change Function.update s 26 (s 19) 3=_ ∧ Function.update s 26 (s 19) 16=_ ∧ Function.update s 26 (s 19) 17=_ ∧
    Function.update s 26 (s 19) 18=_ ∧ Function.update s 26 (s 19) 26=_
  simp (disch := decide) [Function.update_of_ne]

theorem output (s : Store 32) : recode.proc.result s 20=Repack.program.proc.result
    ((assign (26:Fin 32) 19).proc.result s ∘ fields) 5 :=
  Allocation.atPort fields ((assign (26:Fin 32) 19).proc.result s) (Repack.program.proc.result (((assign (26:Fin 32) 19).proc.result s) ∘ fields)) 5

theorem external (s : Store 32) (o : Store 16) (j : Fin 32) (h : 16≤ j.val) :
    Allocation.overlay caller s o j=s j := by
  apply Allocation.away
  rintro ⟨i,rfl⟩
  change 16≤ i.val at h
  exact (Nat.not_le_of_lt i.isLt) h

end Ssc.D1.OriginalValue


