-- Prove2me | Definitions.hex_d0.hex_7d.Def_SscTapeShield
-- name    : SscTapeShield
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:30.279773+00:00
-- url     : https://prove2.me/theorems/d07d0c45-dee0-5a6c-b2a7-51981e519e98
-- title:
--   Nested calls with private storage
-- statement:
--   Place the callee in distinct stacks and preserve the caller's word with polynomial overhead per invocation.

import Definitions.hex_0a.hex_2b.Def_SscTapeCall
import Definitions.hex_7b.hex_cf.Def_SscDirectoryBudget

namespace Ssc.TapeCall

open WordCode WordFunction WordProcedure WordRecords Resources TapeTask StackCode
open OAI.Algorithms.SubexponentialSAT

variable (P : TapeTask.Program)
abbrev slots := P.width+1
abbrev width := slots P+workspace
def slot : Fin (slots P) := Fin.last P.width
def wide : 3≤slots P := P.large.trans (Nat.le_succ _)
def publicSlots : Fin (slots P) ↪ Fin (width P) := visible (slots P) workspace
def guest : Fin P.width ↪ Fin (width P) := Fin.castLEEmb ((Nat.le_succ _).trans (Nat.le_add_right ..))
def keeper : Fin (width P) := publicSlots P (slot P)

def start := archive (wide P) (slot P)
def end_ := restore (wide P) (slot P)
def placed := Workflow.place (Workflow.bankMap (guest P)) P.code
def shield : TapeTask.Program := ⟨width P,(wide P).trans (Nat.le_add_right ..),
  Workflow.sequence (Workflow.word (start P).code.proc) (Workflow.sequence (placed P) (Workflow.word (end_ P).code.proc))⟩

theorem notGuest (i : Fin P.width) : guest P i≠keeper P := by
  intro eq
  have same := congrArg Fin.val eq
  change i.val=P.width at same
  exact (Nat.ne_of_lt i.isLt) same

theorem restrict (s : State) (memo : List Bool) :
    saved (keeper P) s memo ∘ guest P=SharedRegisters.bank P.width s := by
  funext i
  change Function.update (SharedRegisters.bank (width P) s) (keeper P) memo (guest P i)=_
  rw [Function.update_of_ne (notGuest P i)]
  rfl

theorem overlay (s t : State) (memo : List Bool) :
    Allocation.overlay (guest P) (saved (keeper P) s memo) (SharedRegisters.bank P.width t)=
      saved (keeper P) t memo := by
  funext i
  by_cases low : i.val<P.width
  · let j : Fin P.width := ⟨i.val,low⟩
    have eq : guest P j=i := Fin.ext rfl
    rw [←eq,Allocation.atPort]
    exact (congrFun (restrict P t memo) j).symm
  · have away : ¬∃j,guest P j=i := by
      rintro ⟨j,eq⟩
      exact low ((congrArg Fin.val eq) ▸ j.isLt)
    rw [Allocation.away _ _ _ _ away]
    by_cases hit : i=keeper P
    · subst i; simp [saved]
    · have upper := P.large.trans (Nat.le_of_not_gt low)
      simp only [saved,Function.update_of_ne hit,SharedRegisters.blank _ _ upper]

theorem fitsSaved {v B} (j : Fin v) {s : State} {memo : List Bool} (fit : Fits s B) (room : memo.length≤B) :
    Fits (saved j s memo) B := by
  intro i; by_cases hit : i=j
  · subst i; simpa [saved] using room
  · rw [saved,Function.update_of_ne hit]; exact SharedRegisters.fits _ fit i

theorem shieldRun (d : ℕ) : ∃e,∀{B price} (s t : State) (memo : List Bool),2≤B → Fits (wrapped s memo) B →
    Fits s B → Fits t B → memo.length≤B → Executes P d B price s t →
    Executes (shield P) e B price (wrapped s memo) (wrapped t memo) := by
  obtain ⟨a,prepare⟩ := staticRun (start P)
  obtain ⟨b,finish⟩ := staticRun (end_ P)
  let N := Bound.size
  let budget := Bound.add (.mul (.const (width P+3)) (.add N (.const 1))) (Workflow.Bracket.powerOf N d)
  obtain ⟨c,capacity⟩ := budget.power
  let k := a+b+c+d
  refine ⟨k+3,?_⟩
  intro B price s t memo big before fit outFit mem run
  obtain ⟨u,paid,call⟩ := run
  have nonzero : 0<price := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at paid
  have one : 1≤B := by omega
  have max_ (i : ℕ) (h : i≤k) : B^i≤B^k := Nat.pow_le_pow_right one h
  have h0 := max_ a (by dsimp [k]; omega)
  have h1 := max_ b (by dsimp [k]; omega)
  have h2 := max_ c (by dsimp [k]; omega)
  have h3 := max_ d (by dsimp [k]; omega)
  have hidden : 3 ≤ (slot P).val := P.large
  let i := keeper P
  let v := slots P
  obtain ⟨r,pr,pre⟩ := prepare B (SharedRegisters.bank v (wrapped s memo)) big (SharedRegisters.fits _ before)
  rw [show (start P).eval (SharedRegisters.bank v (wrapped s memo))=saved (slot P) s memo from archiveValue (wide P) (slot P) hidden s memo,
    savedScratch (wide P),D1.RecursiveDriver.extendScratch (wide P)] at pre
  obtain ⟨z,pz,post⟩ := finish B (saved (slot P) t memo) big (fitsSaved _ outFit mem)
  rw [show (end_ P).eval (saved (slot P) t memo)=SharedRegisters.bank v (wrapped t memo) from restoreValue (wide P) (slot P) hidden t memo,
    savedScratch (wide P),D1.RecursiveDriver.extendScratch (wide P)] at post
  let startBank := saved i s memo
  have bridge := Workflow.wordPlaced (guest P) P.code startBank (SharedRegisters.bank P.width t) (by
    rw [show startBank ∘ guest P=SharedRegisters.bank P.width s from restrict P s memo]; exact call)
  change (placed P).Returns _ _ u (ListRegisterProgram.wordStore (Allocation.overlay (guest P) (saved (keeper P) s memo) _)) at bridge
  rw [overlay] at bridge
  have packedRoom := packedSize startBank (fitsSaved i fit mem)
  have allowed : (width P+3)*(B+1)+B^d≤B^c := by simpa only [budget,N,Bound.eval,Workflow.Bracket.powerOfEval] using capacity B big
  have fresh := Workflow.widen (placed P) bridge (by omega : _≤B^k)
  have last := Workflow.sequenceReturns _ _ fresh (Workflow.widen _ post h1)
  rw [max_self] at last
  have full := Workflow.sequenceReturns _ _ (Workflow.widen _ pre h0) last
  rw [max_self] at full
  have paid' := paid.trans (Nat.mul_le_mul_right price h3)
  have lower : B^k≤B^k*price := Nat.le_mul_of_pos_right _ nonzero
  have x0 : 0<B^k := Nat.pow_pos (by omega)
  have grow : 8*(B^k*price)≤B^(k+3)*price := by
    rw [pow_add B k 3]; calc _ = (B^k*8)*price := by ring
                       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((by decide : 8≤2^3).trans (Nat.pow_le_pow_left big _)))
  exact ⟨_,by omega,Workflow.widen _ full (Nat.pow_le_pow_right one (by omega : k≤k+3))⟩

end Ssc.TapeCall


