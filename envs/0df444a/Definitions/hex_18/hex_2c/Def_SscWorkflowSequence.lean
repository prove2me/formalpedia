-- Prove2me | Definitions.hex_18.hex_2c.Def_SscWorkflowSequence
-- name    : SscWorkflowSequence
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:51.173526+00:00
-- url     : https://prove2.me/theorems/182c7984-5223-51ed-b20c-97fab7c73c41
-- title:
--   Calling a finite sequence of routines
-- statement:
--   A linked control table is itself a callable routine. Sequencing adds two dispatch instructions and uses the maximum of the two tape bounds.

import Definitions.hex_ba.hex_d0.Def_SscWorkflowPlacement

namespace Ssc.StackCode.Workflow

open WordCode OAI.Algorithms.SubexponentialSAT

/-- A linked system of finite instruction tables can in turn serve as a callable routine. -/
def linked {k I} [Fintype I] (components : I→Routine k) (branches : I→Route k I) (first : I) : Routine k where
  State := Control components
  code := table components branches
  entry := enter components (some first)

theorem linkedReturns {k I B t s out} [Fintype I] {components : I→Routine k} {branches : I→Route k I} {first : I}
    (run : Execution components branches B first s t out) : (linked components branches first).Returns B s t out :=
  ⟨none,rfl,run.run⟩

def pairParts {k} (p q : Routine k) : Bool→Routine k | false=>p | true=>q
def pairRoute (k : ℕ) : Bool→Route k Bool | false=>.go (some true) | true=>.go none

def sequence {k} (p q : Routine k) : Routine k := linked (pairParts p q) (pairRoute k) false

theorem sequenceReturns {k A B t u s a out} (p q : Routine k)
    (first : p.Returns A s t a) (second : q.Returns B a u out) :
    (sequence p q).Returns (max A B) s (t+1+(u+1)) out := by
  apply linkedReturns (components:=pairParts p q) (branches:=pairRoute k) (first:=false)
  exact .next (widen p first (Nat.le_max_left _ _)) rfl (.finish (widen q second (Nat.le_max_right _ _)) rfl)

theorem endBound {k B s t out} {p : Routine k} (r : p.Returns B s t out) : (pack out).length≤B := by
  obtain ⟨_,_,tr⟩ := r
  exact tr.endSize

theorem fitsPacked {v B} {s : Store v} (bounded : (pack (ListRegisterProgram.wordStore s)).length≤B) : Resources.Fits s B := by
  intro j
  let bank := ListRegisterProgram.wordStore s
  have single := Finset.single_le_sum (s:=Finset.univ) (f:=fun i : Fin (v+3)=>(bank i).length)
    (fun _ _=>Nat.zero_le _) (Finset.mem_univ (ListRegisterProgram.port j))
  have word : bank (ListRegisterProgram.port j)=s j := ListRegisterProgram.wordStore_port _ _
  rw [word] at single
  change (pack bank).length≤B at bounded
  rw [BitControl.wordSize] at bounded
  omega

end Ssc.StackCode.Workflow


