-- Prove2me | Definitions.hex_11.hex_f2.Def_SscWorkflowPlacedThen
-- name    : SscWorkflowPlacedThen
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:54.323228+00:00
-- url     : https://prove2.me/theorems/11f2673b-658e-535d-910b-0ab1545701d9
-- title:
--   Place a machine and convert its output
-- statement:
--   Composition of a native register bank with a polynomial output processor preserves separate time and space bounds.

import Definitions.hex_85.hex_19.Def_SscWorkflowBracket

namespace Ssc.StackCode.Workflow

open WordCode WordCode.Resources OAI.Algorithms.SubexponentialSAT

/-- Run a machine in its assigned stack bank, then process its output in the caller. -/
def placedThen {v V} (e : Fin v ↪ Fin V) (p : Routine (v+3)) (after_ : Block V) :=
  sequence (place (bankMap e) p) (word after_.proc)

theorem placedThenRun {v V} (e : Fin v ↪ Fin V) (p : Routine (v+3)) (after_ : Block V)
    (pol : Poly after_) (d : ℕ) : ∃ D : ℕ,∀ {B t W} (s : Store V) (o : Store v),
    2≤B → Fits s B → t≤B^d*2^W →
    p.Returns (B^d) (ListRegisterProgram.wordStore (s ∘ e)) t (ListRegisterProgram.wordStore o) →
    ∃ n≤B^D*2^W,(placedThen e p after_).Returns (B^D) (ListRegisterProgram.wordStore s) n
      (ListRegisterProgram.wordStore (after_.proc.result (Allocation.overlay e s o))) := by
  obtain ⟨f,close⟩ := Bracket.measure after_ pol
  let N := Bound.size
  let H := Bound.add (.add (.mul (.const (V+3)) (.add N (.const 1))) (Bracket.powerOf N d)) (.const 2)
  let all_ := Bound.add (.add (.add H (Bracket.powerOf H f)) (Bracket.powerOf N d)) (.const 4)
  obtain ⟨D,bound⟩ := all_.power
  refine ⟨D,?_⟩
  intro B t W s o big fits price trace
  let h := (V+3)*(B+1)+B^d+2
  let max_ := h+h^f+B^d+4
  have uniform : max_≤B^D := by simpa only [all_,H,N,Bound.eval,Bracket.powerOfEval,max_,h] using bound B big
  have space := packedSize s fits
  have start := wordPlaced e p s o trace
  have cap : (pack (ListRegisterProgram.wordStore s)).length+B^d≤h := by dsimp [h]; omega
  have first := widen _ start cap
  have end_ := endBound first
  let u := Allocation.overlay e s o
  change (pack (ListRegisterProgram.wordStore u)).length≤h at end_
  have large : 2≤h := by dsimp [h]; omega
  have cost := (close h u large (fitsPacked end_)).1
  obtain ⟨a,ha,last⟩ := wordReturns after_.proc u (B:=max_) (by change _≤h+h^f+B^d+4; omega)
  have final_ := sequenceReturns _ _ (widen _ first (show h≤max_ by dsimp [max_]; omega)) last
  rw [max_self] at final_
  have factor := Nat.mul_le_mul_left (h^f+3) (Nat.one_le_two_pow (n:=W))
  have overhead : h^f+3≤(h^f+3)*2^W := by simpa only [Nat.mul_one] using factor
  have total : t+1+(a+1)≤B^D*2^W := calc
    _ ≤ B^d*2^W+(h^f+3) := by omega
    _ ≤ B^d*2^W+(h^f+3)*2^W := Nat.add_le_add_left overhead _
    _ = (B^d+(h^f+3))*2^W := (Nat.add_mul ..).symm
    _ ≤ B^D*2^W := Nat.mul_le_mul_right _ ((show B^d+(h^f+3)≤max_ by dsimp [max_]; omega).trans uniform)
  exact ⟨_,total,widen _ final_ uniform⟩

end Ssc.StackCode.Workflow


