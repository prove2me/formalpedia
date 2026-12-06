-- Prove2me | Definitions.hex_94.hex_b2.Def_SscHornerProgram
-- name    : SscHornerProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:07.126229+00:00
-- url     : https://prove2.me/theorems/94b25edf-e22b-5bb9-9051-1209036f2d90
-- title:
--   A fixed program for monic quotient arithmetic
-- statement:
--   With the quotient coefficients supplied in protected registers, the program applies Horner multiplication and returns one bounded-width packed vector.

import Definitions.hex_b3.hex_32.Def_SscWordPlan

namespace Ssc.D1.HornerProgram

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def nextCommands : List Cmd := [
  .bits BinaryWord.take 9 7 3, .bits BinaryWord.rev 9 9 9,
  .bits BinaryWord.rev 10 6 6, .bits BinaryWord.take 10 10 3, .bits BinaryWord.rev 10 10 10,
  .bits BinaryWord.broadcast 12 10 4, .ring .mul 13 12 5,
  .bits BinaryWord.zeros 11 3 3, .bits BinaryWord.cat 11 11 6, .bits BinaryWord.take 11 11 0,
  .ring .sub 11 11 13, .bits BinaryWord.broadcast 14 9 4, .ring .mul 15 14 0, .ring .add 17 15 11]

def trim (v : ℕ) : Fin 5 ↪ Fin (v+32) :=
  (⟨![17,0,6,22,23],by decide⟩ : Fin 5 ↪ Reg).trans (publicPort v)

def core {v} (K : Kernel v) : Word v := LocalOutput.run (trim v) (program K nextCommands)

def consume : Cmd := .bits BinaryWord.drop 7 7 3

def step {v} (K : Kernel v) : Word v := seq (core K) (call K consume)

theorem cropWrites {v} (e : Fin 5 ↪ Fin v) :
    (LocalOutput.crop e).writes={e 0,e 2,e 3,e 4} := by
  have h : WordChunk.program.writes={0,2,3,4} := by decide
  simp only [LocalOutput.crop,Allocation.place,h,Finset.map_insert,Finset.map_singleton]

theorem corePort {v} (K : Kernel v) (j : Reg) : publicPort v j∈(core K).writes ↔
    j∈nextCommands.map dest ∨ j=17 ∨ j=6 ∨ j=22 ∨ j=23 := by
  rw [core,LocalOutput.writes,LocalOutput.touched,cropWrites]
  change _∈(program K nextCommands).writes∪{publicPort v 17,publicPort v 6,publicPort v 22,publicPort v 23} ↔ _
  simp only [Finset.mem_union,WordPlan.modified,Finset.mem_insert,Finset.mem_singleton,pp]

theorem coreSafe {v} (K : Kernel v) (i : Fin v) (inside : i∈K.settings) : internal v i∉(core K).writes := by
  rw [core,LocalOutput.writes,LocalOutput.touched,cropWrites]
  change _∉(program K nextCommands).writes∪{publicPort v 17,publicPort v 6,publicPort v 22,publicPort v 23}
  simp [WordPlan.settingsSafe K _ i inside]

theorem stepPort {v} (K : Kernel v) (j : Reg) : publicPort v j∈(step K).writes ↔
    (j∈nextCommands.map dest ∨ j=17 ∨ j=6 ∨ j=22 ∨ j=23) ∨ j=7 := by
  change _∈(core K).writes∪(call K consume).writes ↔ _
  simp only [Finset.mem_union,corePort,callWrites,consume,dest]

theorem stepSafe {v} (K : Kernel v) (i : Fin v) (inside : i∈K.settings) : internal v i∉(step K).writes := by
  simp [step,seq,coreSafe K i inside,callSafe K consume i inside]

theorem inputFree {v} (K : Kernel v) : publicPort v 0∉(program K nextCommands).writes := by
  rw [WordPlan.modified]; decide

theorem guardFree {v} (K : Kernel v) : publicPort v 8∉(step K).writes := by
  rw [stepPort]; decide

theorem bitStable {v} (K : Kernel v) (b : BinaryWord.Primitive) (z x y : Reg) (stable : Stable b.code) :
    Stable (call K (.bits b z x y)) := growth_seq (assign_stable _ _) (growth_seq (assign_stable _ _)
      (growth_seq (Allocation.growth _ stable) (growth_seq (assign_stable _ _) stable_skip)))

theorem stepStable {v} (K : Kernel v) : Stable (step K) :=
  growth_seq (LocalOutput.bounded _ _ (inputFree K)) (bitStable K BinaryWord.drop 7 7 3
    (growth_seq WordChunk.stable (assign_stable _ _)))

theorem stepPoly {v} (K : Kernel v) : Poly (step K) :=
  poly_seq (LocalOutput.polynomial _ _ (WordPlan.polynomial K nextCommands)) (callPoly _ consume)

def rounds {v} (K : Kernel v) := times (publicPort v 8) (step K) (guardFree K)

def init : List Cmd := [.bits BinaryWord.zeros 6 0 0,.bits BinaryWord.rev 7 1 1,.bits BinaryWord.copy 8 4 4]
def finish : Cmd := .bits BinaryWord.copy 17 6 6

def calculation {v} (K : Kernel v) : Op→Word v
  | .add => call K (.ring .add 17 0 1)
  | .sub => call K (.ring .sub 17 0 1)
  | .mul => seq (program K init) (seq (rounds K) (call K finish))

def exportPort (v : ℕ) : Fin 5 ↪ Fin (v+32) :=
  (⟨![17,0,2,22,23],by decide⟩ : Fin 5 ↪ Reg).trans (publicPort v)

def code {v} (K : Kernel v) (op : Op) := LocalOutput.run (exportPort v) (calculation K op)

theorem calcSafe {v} (K : Kernel v) (op : Op) (i : Fin v) (inside : i∈K.settings) :
    internal v i∉(calculation K op).writes := by
  cases op with
  | add => exact callSafe K _ _ inside
  | sub => exact callSafe K _ _ inside
  | mul => simp [calculation,seq,rounds,times,WordPlan.settingsSafe K init i inside,callSafe K finish i inside,stepSafe K i inside]

theorem untouched {v} (K : Kernel v) (op : Op) (j : Reg) (h : j=0 ∨ j=3 ∨ j=4 ∨ j=5) :
    publicPort v j∉(calculation K op).writes := by
  cases op <;> rcases h with rfl|rfl|rfl|rfl <;>
    simp only [calculation,seq,rounds,times,Finset.mem_union,Finset.mem_insert,WordPlan.modified,callWrites,stepPort,pp] <;> decide

theorem calcPoly {v} (K : Kernel v) (op : Op) : Poly (calculation K op) := by
  cases op with
  | add => exact callPoly _ _
  | sub => exact callPoly _ _
  | mul => exact poly_seq (WordPlan.polynomial _ _) (poly_seq (times_poly _ _ (guardFree K) (stepPoly K) (stepStable K))
      (callPoly _ finish))

def configuration {v} (K : Kernel v) := {publicPort v 3,publicPort v 4,publicPort v 5} ∪ K.settings.map (internal v)

def kernel {v} (K : Kernel v) : Kernel (v+32) where
  left := publicPort v 0
  right := publicPort v 1
  output := publicPort v 2
  separate := (publicPort v).injective.ne (by decide)
  settings := configuration K
  leftFree := by simp (disch := decide) [configuration,Finset.mem_map]
  rightFree := by simp (disch := decide) [configuration,Finset.mem_map]
  code := code K
  settingsSafe op j hj := by
    change j∈_∪_ at hj
    rw [code,LocalOutput.writes,LocalOutput.touched,cropWrites]
    change j∉(calculation K op).writes∪{publicPort v 17,publicPort v 2,publicPort v 22,publicPort v 23}
    rcases Finset.mem_union.mp hj with h|h
    · change j∈{publicPort v 3,publicPort v 4,publicPort v 5} at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> simp (disch := decide) [untouched]
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      simp [calcSafe K op i hi]
  time op := LocalOutput.polynomial _ _ (calcPoly _ _)
  space op := LocalOutput.bounded _ _ (untouched K op 0 (Or.inl rfl))

end Ssc.D1.HornerProgram


