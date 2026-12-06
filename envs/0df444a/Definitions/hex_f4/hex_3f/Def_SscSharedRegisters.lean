-- Prove2me | Definitions.hex_f4.hex_3f.Def_SscSharedRegisters
-- name    : SscSharedRegisters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:57.606883+00:00
-- url     : https://prove2.me/theorems/f43f6ef7-7b06-52de-a10a-ef787a0c1bed
-- title:
--   Shared visible register bank
-- statement:
--   Embed both machine routines in a common bank while preserving the public fields and the original run length.

import Definitions.hex_18.hex_2c.Def_SscWorkflowSequence
import Definitions.hex_85.hex_19.Def_SscWorkflowBracket

namespace Ssc.StackCode.SharedRegisters

open WordCode WordCode.Resources Workflow OAI.Algorithms.SubexponentialSAT

def bank (N : ℕ) (s : Store 3) : Store N :=
  fun i=>if h : i.val<3 then s ⟨i.val,h⟩ else []

theorem small {N} (s : Store 3) (i : Fin N) (h : i.val<3) : bank N s i=s ⟨i.val,h⟩ := dif_pos h
theorem blank {N} (s : Store 3) (i : Fin N) (h : 3 ≤ i.val) : bank N s i=[] := dif_neg (Nat.not_lt.mpr h)

theorem fits {N B} (s : Store 3) (all_ : Fits s B) : Fits (bank N s) B := by
  intro i; by_cases h : i.val<3
  · rw [small _ _ h]; exact all_ _
  · rw [blank _ _ (Nat.le_of_not_gt h)]; exact Nat.zero_le _

theorem restriction {n N} (h : n ≤ N) (s : Store 3) : bank N s ∘ Fin.castLEEmb h=bank n s := rfl

theorem overlay {n N} (large : 3 ≤ n) (h : n ≤ N) (s t : Store 3) :
    Allocation.overlay (Fin.castLEEmb h) (bank N s) (bank n t)=bank N t := by
  funext i
  by_cases hit : i.val<n
  · let j := (⟨i.val,hit⟩ : Fin n)
    have eq : (Fin.castLEEmb h) j=i := Fin.ext rfl
    rw [←eq,Allocation.atPort]; rfl
  · have away : ¬∃j,(Fin.castLEEmb h) j=i := by
      rintro ⟨j,e⟩
      exact hit ((congrArg Fin.val e) ▸ j.isLt)
    have upper : 3 ≤ i.val := by omega
    rw [Allocation.away _ _ _ _ away,blank _ _ upper,blank _ _ upper]

def extend {n N} (h : n ≤ N) (p : Workflow.Routine (n+3)) := place (bankMap (Fin.castLEEmb h)) p

theorem run {n N} (large : 3 ≤ n) (h : n ≤ N) (p : Workflow.Routine (n+3)) (d : ℕ) :
    ∃D,∀ (B t : ℕ) (a b : Store 3),2 ≤ B → Fits a B →
    p.Returns (B^d) (ListRegisterProgram.wordStore (bank n a)) t (ListRegisterProgram.wordStore (bank n b)) →
    (extend h p).Returns (B^D) (ListRegisterProgram.wordStore (bank N a)) t (ListRegisterProgram.wordStore (bank N b)) := by
  let cap := Bound.add (.mul (.const (N+3)) (.add Bound.size (.const 1))) (Bracket.powerOf Bound.size d)
  obtain ⟨D,bound⟩ := cap.power
  refine ⟨D,?_⟩
  intro B t a b enough fit work
  have placed := wordPlaced (Fin.castLEEmb h) p (bank N a) (bank n b) work
  rw [overlay large h a b] at placed
  have space := packedSize (bank N a) (fits a fit)
  have size : (N+3)*(B+1)+B^d ≤ B^D := by simpa only [cap,Bound.eval,Bracket.powerOfEval] using bound B enough
  exact widen _ placed (by omega)

end Ssc.StackCode.SharedRegisters


