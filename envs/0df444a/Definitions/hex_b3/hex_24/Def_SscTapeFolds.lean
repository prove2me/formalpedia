-- Prove2me | Definitions.hex_b3.hex_24.Def_SscTapeFolds
-- name    : SscTapeFolds
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:50.967559+00:00
-- url     : https://prove2.me/theorems/b324c2e2-e1c6-545a-be25-ffac353eec45
-- title:
--   Composition of physical runs
-- statement:
--   Execute nested calls with private saved state and compose their transition and tape bounds.

import Definitions.hex_d0.hex_7d.Def_SscTapeShield
import Definitions.hex_5b.hex_32.Def_SscTapeLoops

namespace Ssc.TapeTask

open D1 WordCode WordFunction WordRecords Resources

abbrev Columns (f : State→State) := ∀i,Routine (fun s=>f s i)

variable {prep post : State→State} (A : Columns prep) (Z : Columns post) (P : Program)

/-- Save the caller's word, run the callee, and perform one polynomial update using its answer. -/
def invoke := sequence (transform A) (sequence (TapeCall.shield P) (transform Z))

theorem invokeRun (d : ℕ) : ∃e,∀{B fee} (s x y : State) (memo : List Bool),2≤B → 0<fee →
    Fits s B → Fits x B → Fits y B → Fits (TapeCall.wrapped x memo) B → Fits (TapeCall.wrapped y memo) B →
    memo.length≤B → prep s=TapeCall.wrapped x memo → Executes P d B fee x y →
    Executes (invoke A Z P) e B fee s (post (TapeCall.wrapped y memo)) := by
  obtain ⟨a,pre⟩ := transformRun A
  obtain ⟨b,after_⟩ := transformRun Z
  obtain ⟨v,hold⟩ := TapeCall.shieldRun P d
  obtain ⟨c,tail_⟩ := sequenceRun (TapeCall.shield P) (transform Z) v b
  obtain ⟨e,whole⟩ := sequenceRun (transform A) (sequence (TapeCall.shield P) (transform Z)) a c
  refine ⟨e+2,?_⟩
  intro B fee s x y memo big positive stateFit xFit yFit packedIn packedOut memoFit eq guest
  have entry := pre B s big stateFit
  rw [eq] at entry
  have inner := hold x y memo big packedIn xFit yFit memoFit guest
  have final_ := after_ B _ big packedOut
  apply charge (whole big stateFit packedIn entry (tail_ big packedIn packedOut inner final_)) (by omega)
  have low : 4≤B^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left big _)
  have := Nat.mul_le_mul_right fee low
  omega

/-- Compile initialization, a flag-controlled stream of rounds and the final output operation. -/
def drive := sequence (transform A) (sequence (loop P) (transform Z))

theorem driveRun (d : ℕ) : ∃e,∀{B fee} (s : State) (xs : ℕ→State) (n : ℕ),2≤B → 0<n → 0<fee →
    Fits s B → Fits (xs 0) B → Fits (xs n) B → prep s=xs 0 →
    (∀j<n,Executes P d B fee (xs j) (xs (j+1))) →
    (∀j,0<j → j<n → xs j 2≠[]) → xs n 2=[] →
    Executes (drive A Z P) e B (n*fee) s (post (xs n)) := by
  obtain ⟨a,pre⟩ := transformRun A
  obtain ⟨b,end_⟩ := transformRun Z
  obtain ⟨v,tail_⟩ := sequenceRun (loop P) (transform Z) (d+1) b
  obtain ⟨e,whole⟩ := sequenceRun (transform A) (sequence (loop P) (transform Z)) a v
  refine ⟨e+2,?_⟩
  intro B fee s xs n big pos positive inputFit startFit endFit eq step live done_
  have start := pre B s big inputFit
  rw [eq] at start
  have l := rounds xs n pos big step live done_
  have out := end_ B _ big endFit
  apply charge (whole big inputFit startFit start (tail_ big startFit endFit l out)) (by omega)
  have lower : 4≤B^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left big _)
  have pos' := Nat.mul_pos pos positive
  have := Nat.mul_le_mul_right (n*fee) lower
  omega

theorem liftBase {P : Program} {d B H u : ℕ} {x y : State} (run : Executes P d B u x y) (le : B≤H) :
    Executes P d H u x y := by
  obtain ⟨z,paid,trace⟩ := run
  have more := Nat.pow_le_pow_left le d
  exact ⟨z,paid.trans (Nat.mul_le_mul_right _ more),StackCode.Workflow.widen _ trace more⟩

theorem fitsWrapped (s : State) (memo : List Bool) {B : ℕ} (fit : Fits s B)
    (space : (framed (s 0) memo).length≤B) : Fits (TapeCall.wrapped s memo) B := by
  intro j
  by_cases eq : j=0
  · subst j; simpa only [TapeCall.wrapped,Function.update_self] using space
  · simpa only [TapeCall.wrapped,Function.update_of_ne eq] using fit j

end Ssc.TapeTask


