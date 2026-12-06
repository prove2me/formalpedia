-- Prove2me | Definitions.hex_ee.hex_2b.Def_SscLocalOutput
-- name    : SscLocalOutput
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:57.355613+00:00
-- url     : https://prove2.me/theorems/ee2bf942-75d9-5b4d-824a-e5a5f58abfbf
-- title:
--   Exporting a fixed-width local result
-- statement:
--   A finite wrapper bounds the exported width on arbitrary input, clears the program's other written registers and preserves its polynomial run bound.

import Definitions.hex_a6.hex_27.Def_SscChunkFrame
import Definitions.hex_2b.hex_f0.Def_SscLoopResources

namespace Ssc.WordCode.LocalOutput

open Block Resources

/-- Erases the scratch registers touched by an invocation, in fixed address order. -/
def eraseWords {v} (xs : List (Fin v)) : Block v := series (xs.map clear)

theorem eraseAt {v} (xs : List (Fin v)) (s : Store v) (j : Fin v) :
    (eraseWords xs).proc.result s j=if j∈xs then [] else s j := by
  induction xs generalizing s with
  | nil => simp [eraseWords,series,skip]
  | cons x xs ih =>
    change (eraseWords xs).proc.result ((clear x).proc.result s) j=_
    rw [ih]
    by_cases eq : j=x <;> by_cases inside : j∈xs <;> simp_all [clear]

theorem eraseWrites {v} (xs : List (Fin v)) : (eraseWords xs).writes=xs.toFinset := by
  induction xs with
  | nil => simp [eraseWords,series,skip]
  | cons x xs ih =>
    change {x}∪(eraseWords xs).writes=_
    rw [ih]; simp

theorem erasePoly {v} (xs : List (Fin v)) : Poly (eraseWords xs) :=
  series_poly _ (by simp only [List.mem_map]; rintro x ⟨i,_,rfl⟩; exact clear_poly i)

def crop {v} (e : Fin 5 ↪ Fin v) := Allocation.place e WordChunk.program

private theorem cropWrites {v} (e : Fin 5 ↪ Fin v) :
    (crop e).writes={e 0,e 2,e 3,e 4} := by
  have eq : WordChunk.program.writes={0,2,3,4} := by decide
  simp only [crop,Allocation.place,eq,Finset.map_insert,Finset.map_singleton]

def touched {v} (e : Fin 5 ↪ Fin v) (b : Block v) := b.writes∪(crop e).writes

def scratch {v} (e : Fin 5 ↪ Fin v) (b : Block v) :=
  (List.finRange v).filter (fun i => decide (i∈touched e b ∧ i≠e 2))

@[simp] theorem inScratch {v} (e : Fin 5 ↪ Fin v) (b : Block v) (j : Fin v) :
    j∈scratch e b ↔ j∈touched e b ∧ j≠e 2 := by simp [scratch]

/-- Exports one bounded-width word from a local computation. All its other written
registers are cleared. Register 1 in the layout holds the original width template. -/
def run {v} (e : Fin 5 ↪ Fin v) (b : Block v) : Block v :=
  seq (seq b (crop e)) (eraseWords (scratch e b))

theorem writes {v} (e : Fin 5 ↪ Fin v) (b : Block v) : (run e b).writes=touched e b := by
  change touched e b∪(eraseWords (scratch e b)).writes=_
  rw [eraseWrites]
  apply Finset.union_eq_left.mpr
  intro j hj
  exact ((inScratch e b j).mp (List.mem_toFinset.mp hj)).1

theorem output {v} (e : Fin 5 ↪ Fin v) (b : Block v) (s : Store v) :
    (run e b).proc.result s (e 2)=
      WordChunk.padded ((b.proc.result s) (e 1)).length ((b.proc.result s) (e 0)) := by
  let t := b.proc.result s
  change (eraseWords (scratch e b)).proc.result ((crop e).proc.result t) (e 2)=_
  rw [eraseAt,if_neg (by simp)]
  exact (Allocation.atPort e t _ WordChunk.dst).trans (WordChunk.run (t ∘ e)).1

theorem polynomial {v} (e : Fin 5 ↪ Fin v) (b : Block v) (h : Poly b) : Poly (run e b) :=
  poly_seq (poly_seq h (Allocation.polynomial e WordChunk.polynomial)) (erasePoly _)

theorem bounded {v} (e : Fin 5 ↪ Fin v) (b : Block v) (width : e 1∉b.writes) : Stable (run e b) := by
  intro n s _ init j
  by_cases isOut : j=e 2
  · subst j; rw [output,WordChunk.length,b.frame _ width]; exact init _
  by_cases used : j∈touched e b
  · change ((eraseWords (scratch e b)).proc.result _ j).length≤_
    rw [eraseAt,if_pos ((inScratch e b j).mpr ⟨used,isOut⟩)]
    exact Nat.zero_le _
  · rw [show (run e b).proc.result s j=s j from (run e b).frame j ((writes e b) ▸ used) s]
    exact init _

end Ssc.WordCode.LocalOutput


