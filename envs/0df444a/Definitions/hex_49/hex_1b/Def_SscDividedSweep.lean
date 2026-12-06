-- Prove2me | Definitions.hex_49.hex_1b.Def_SscDividedSweep
-- name    : SscDividedSweep
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:04.170347+00:00
-- url     : https://prove2.me/theorems/491b7f92-13a4-57a0-9942-3ddb78fd978c
-- title:
--   Streaming a table of divided differences
-- statement:
--   The program reads packed pairs of abscissas and ordinates, applies the divided-difference update and accumulates the next table.

import Definitions.hex_fe.hex_69.Def_SscDifferenceProgram
import Definitions.hex_d2.hex_f3.Def_SscFieldGrowth

namespace Ssc.D1.DividedSweep

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

inductive Slot | abscissa | ordinate | result

def source : Slot→Reg
  | .abscissa | .ordinate => 17
  | .result => 23

def target : Slot→Reg
  | .abscissa => 10 | .ordinate => 11 | .result => 15

def layout (v : ℕ) (d : Slot) : Fin 5 ↪ Fin (v+32) :=
  (⟨![source d,18,target d,21,22],by cases d <;> decide⟩ : Fin 5 ↪ Reg).trans (publicPort v)

def field (v : ℕ) (d : Slot) := Allocation.place (layout v d) WordChunk.program

theorem fieldWrites (v : ℕ) (d : Slot) : (field v d).writes=
    {publicPort v (source d),publicPort v (target d),publicPort v 21,publicPort v 22} := by
  have h : WordChunk.program.writes={0,2,3,4} := by decide
  simp only [field,Allocation.place,h,Finset.map_insert,Finset.map_singleton]
  rfl

theorem fieldEffect {v} (d : Slot) (s : Store (v+32)) :
    let n := (s (publicPort v 18)).length
    let input := s (publicPort v (source d))
    (field v d).proc.result s=Function.update (Function.update (Function.update (Function.update s
      (publicPort v (source d)) (input.drop n)) (publicPort v (target d)) (WordChunk.padded n input))
      (publicPort v 21) []) (publicPort v 22) [] :=
  WordChunk.effect (layout v d) s

@[local simp] private theorem updated {v} (s : Store (v+32)) (i j : Reg) (w : List Bool) :
    Function.update s (publicPort v i) w (publicPort v j)=if j=i then w else s (publicPort v j) := by
  by_cases h : j=i <;> simp_all [Function.update_apply]

def load (v : ℕ) := seq (field v .abscissa) (field v .ordinate)
def shrink (v : ℕ) := seq (assign (publicPort v 23) (publicPort v 15)) (field v .result)
def work {v} (K : Kernel v) := seq (load v) (seq (DifferenceProgram.program K) (shrink v))
def appendPair (v : ℕ) := seq (append (publicPort v 19) (publicPort v 10)) (append (publicPort v 19) (publicPort v 15))
def row {v} (K : Kernel v) := seq (work K) (appendPair v)

theorem shrinkValue {v} (s : Store (v+32)) : (shrink v).proc.result s (publicPort v 15)=
    WordChunk.padded (s (publicPort v 18)).length (s (publicPort v 15)) := by
  simp (disch := decide) [shrink,seq,assign,fieldEffect,source,target]

theorem loaded {v} (s : Store (v+32)) :
    let w := (s (publicPort v 18)).length
    let input := s (publicPort v 17)
    let t := (load v).proc.result s
    t (publicPort v 10)=WordChunk.padded w input ∧ t (publicPort v 11)=WordChunk.padded w (input.drop w) ∧
    t (publicPort v 17)=(input.drop w).drop w := by simp (disch := decide) [load,seq,fieldEffect,source,target]

theorem loadFree (v : ℕ) (i : Reg) (h : i∉([10,11,17,21,22] : List Reg)) : publicPort v i∉(load v).writes := by
  simp only [List.mem_cons,List.not_mem_nil,not_or] at h
  simp_all [load,seq,fieldWrites,source,target]

theorem shrinkFree (v : ℕ) (i : Reg) (h : i∉([15,21,22,23] : List Reg)) : publicPort v i∉(shrink v).writes := by
  simp only [List.mem_cons,List.not_mem_nil,not_or] at h
  simp_all [shrink,seq,assign,fieldWrites,source,target]

theorem workFree {v} (K : Kernel v) (i : Reg) (h : i∈([8,9,12,13,14,18,19,20] : List Reg)) :
    publicPort v i∉(work K).writes := by
  simp only [work,seq,Finset.mem_union,not_or]
  have rules (a : Reg) (ok : a∈([8,9,12,13,14,18,19,20] : List Reg)) :
      a∉([10,11,17,21,22] : List Reg) ∧ a∉([0,1,2,3,4,5,6,7,15,16] : List Reg) ∧
      a∉([15,21,22,23] : List Reg) := by revert a; decide
  obtain ⟨l,p,c⟩ := rules i h
  exact ⟨loadFree _ _ l,fun hh=>p ((DifferenceProgram.writesPublic K i).mp hh),shrinkFree _ _ c⟩

theorem rowFree {v} (K : Kernel v) (i : Reg) (h : i∈([8,9,12,13,14,18,20] : List Reg)) :
    publicPort v i∉(row K).writes := by
  have wrap (j : Reg) : j∈([8,9,12,13,14,18,20] : List Reg) →
      j∈([8,9,12,13,14,18,19,20] : List Reg) ∧ j≠19 := by revert j; decide
  obtain ⟨ok,neq⟩ := wrap i h
  simp [row,appendPair,seq,append,workFree K i ok,neq]

theorem settings {v} (K : Kernel v) (i : Fin v) (h : i∈K.settings) : internal v i∉(row K).writes := by
  simp [row,appendPair,work,load,shrink,seq,append,assign,fieldWrites,DifferenceProgram.keepsSettings K i h]

theorem stable {v} (K : Kernel v) : Stable (work K) :=
  growth_seq (growth_seq (Allocation.growth _ WordChunk.stable) (Allocation.growth _ WordChunk.stable))
    (growth_seq (DifferenceProgram.stable K) (growth_seq (assign_stable _ _) (Allocation.growth _ WordChunk.stable)))

theorem polynomial {v} (K : Kernel v) : Poly (row K) :=
  poly_seq (poly_seq (poly_seq (Allocation.polynomial _ WordChunk.polynomial) (Allocation.polynomial _ WordChunk.polynomial))
    (poly_seq (DifferenceProgram.polynomial K) (poly_seq (assign_poly _ _) (Allocation.polynomial _ WordChunk.polynomial))))
    (poly_seq (append_poly _ _) (append_poly _ _))

theorem unaffected {v} (K : Kernel v) (s : Store (v+32)) (j : Reg) (hj : j=10 ∨ j=17 ∨ j=18) :
    (work K).proc.result s (publicPort v j)=(load v).proc.result s (publicPort v j) := by
  let a := (load v).proc.result s
  let b := (DifferenceProgram.program K).proc.result a
  have p : publicPort v j∉(DifferenceProgram.program K).writes := by rw [DifferenceProgram.writesPublic]; rcases hj with rfl|rfl|rfl <;> decide
  have c : publicPort v j∉(shrink v).writes := shrinkFree _ _ (by rcases hj with rfl|rfl|rfl <;> decide)
  exact ((shrink v).frame _ c b).trans ((DifferenceProgram.program K).frame _ p a)

theorem widthOfOutputs {v} (K : Kernel v) (s : Store (v+32)) :
    let w := (s (publicPort v 18)).length
    let z := (work K).proc.result s
    (z (publicPort v 10)).length=w ∧ (z (publicPort v 15)).length=w := by
  let a := (load v).proc.result s
  let b := (DifferenceProgram.program K).proc.result a
  constructor
  · rw [unaffected K s 10 (by decide),(loaded s).1,WordChunk.length]
  · change ((shrink v).proc.result b (publicPort v 15)).length=_
    rw [shrinkValue,WordChunk.length]
    have p : publicPort v 18∉(DifferenceProgram.program K).writes := by rw [DifferenceProgram.writesPublic]; decide
    exact congrArg List.length (((DifferenceProgram.program K).frame _ p a).trans ((load v).frame _ (loadFree _ _ (by decide)) s))

theorem rowGrowth {v} (K : Kernel v) : FieldGrowth (row K) (publicPort v 18) 2 := by
  intro n s hn hs
  let t := (work K).proc.result s
  have fits : Fits t n := stable K n s hn hs
  obtain ⟨x,y⟩ := widthOfOutputs K s
  let w := (s (publicPort v 18)).length
  let a := (append (publicPort v 19) (publicPort v 10)).proc.result t
  change (t (publicPort v 10)).length=w at x
  change (t (publicPort v 15)).length=w at y
  have la : (a (publicPort v 19)).length≤n+w := by
    rw [show a (publicPort v 19)=t (publicPort v 19)++t (publicPort v 10) from Function.update_self ..,List.length_append,x]
    exact Nat.add_le_add_right (fits (publicPort v 19)) w
  have fa : Fits a (n+w) := fits_update (fits_mono fits (by omega)) _ _ (by simpa [a,append] using la)
  have ly : (a (publicPort v 15)).length=w := by simpa (disch := decide) [a,append] using y
  change Fits (Function.update a (publicPort v 19) (a (publicPort v 19)++a (publicPort v 15))) (n+2*w)
  apply fits_update (fits_mono fa (by omega))
  rw [List.length_append,ly]
  omega

def rows {v} (K : Kernel v) := times (publicPort v 20) (row K) (rowFree K 20 (by decide))

theorem rowsPoly {v} (K : Kernel v) : Poly (rows K) :=
  poly_fields _ _ (rowFree K 20 (by decide)) _ ((publicPort v).injective.ne (by decide : (18:Reg)≠20))
    ((row K).frame _ (rowFree K 18 (by decide))) 2 (polynomial K) (rowGrowth K)

end Ssc.D1.DividedSweep


