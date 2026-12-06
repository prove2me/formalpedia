-- Prove2me | Definitions.hex_a9.hex_86.Def_SscStaticRegisters
-- name    : SscStaticRegisters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:13.814128+00:00
-- url     : https://prove2.me/theorems/a98614e5-c1be-5fe1-b0b0-546a63429851
-- title:
--   Auxiliary registers of a fixed program
-- statement:
--   Place word-program subroutines in a fixed register bank.

import Definitions.hex_f4.hex_3f.Def_SscSharedRegisters
import Definitions.hex_5d.hex_e6.Def_SscRecursiveDriver

namespace Ssc.StackCode.StaticRegisters

open WordCode WordCode.Resources WordCode.WordProcedure Workflow OAI.Algorithms.SubexponentialSAT

variable {w : ℕ} (cmd : Command 3 w)

theorem image (s : Store 3) : cmd.code.proc.result (initial w s)=initial w (cmd.eval s) := by
  have visible_ : initial w s ∘ visible 3 w=s := funext (initialInput _)
  have top := cmd.result (initial w s)
  rw [visible_] at top
  funext i
  refine Fin.addCases (m:=3) (n:=w) (fun j=>?_) (fun j=>?_) i
  · change _=initial w _ (visible 3 w j)
    rw [initialInput]; exact congrFun top j
  · have released := cmd.released (initial w s) j
    rw [initialScratch] at released
    change _=initial w _ (scratch 3 w j)
    rw [initialScratch]; exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero released)

theorem run : ∃D,∀ (B : ℕ) (s : Store 3),2≤B → Fits s B → ∃t≤B^D,
    (word cmd.code.proc).Returns (B^D) (ListRegisterProgram.wordStore (SharedRegisters.bank (3+w) s)) t
      (ListRegisterProgram.wordStore (SharedRegisters.bank (3+w) (cmd.eval s))) := by
  obtain ⟨e,eff⟩ := Bracket.measure cmd.code cmd.polynomial
  let size := Bound.size
  let cost := Bound.add (.add (.mul (.const (3+w+3)) (.add size (.const 1))) (Bracket.powerOf size e)) (.const 2)
  obtain ⟨D,cap⟩ := cost.power
  refine ⟨D,?_⟩
  intro B s big small
  let xs := SharedRegisters.bank (3+w) s
  have fit := SharedRegisters.fits (N:=3+w) s small
  have time_ := (eff B xs big fit).1
  have packed := packedSize xs fit
  have room : (3+w+3)*(B+1)+B^e+2≤B^D := by simpa only [cost,size,Bound.eval,Bracket.powerOfEval] using cap B big
  obtain ⟨t,h,go⟩ := wordReturns cmd.code.proc xs (B:=B^D) (by omega)
  have change_ : cmd.code.proc.result xs=SharedRegisters.bank (3+w) (cmd.eval s) := by
    simpa only [D1.RecursiveDriver.withScratch] using image cmd s
  rw [change_] at go
  exact ⟨t,by omega,go⟩

end Ssc.StackCode.StaticRegisters


