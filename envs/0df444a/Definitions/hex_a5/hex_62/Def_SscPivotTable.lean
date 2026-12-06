-- Prove2me | Definitions.hex_a5.hex_62.Def_SscPivotTable
-- name    : SscPivotTable
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:50.978026+00:00
-- url     : https://prove2.me/theorems/a562c9cf-6823-5d3e-a368-b36bf0dbd579
-- title:
--   Storage for the interpolation pivots
-- statement:
--   A fixed-capacity word stores the saved leading pair at every stage of interpolation.

import Definitions.hex_4b.hex_57.Def_SscDividedRows
import Definitions.hex_ee.hex_2b.Def_SscLocalOutput

namespace Ssc.D1.PivotTable

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def bank (v : ℕ) := internal (v+32)
def outer (v : ℕ) := publicPort (v+32)
def inner (v : ℕ) (i : Reg) := bank v (publicPort v i)
def parameter {v : ℕ} (i : Fin v) := bank v (internal v i)

@[simp] theorem outside {v} (i : Reg) (j : Fin (v+32)) : outer v i≠bank v j := pi _ _
@[simp] theorem outside' {v} (j : Fin (v+32)) (i : Reg) : bank v j≠outer v i := ip _ _
@[simp] theorem oo {v} {i j : Reg} : outer v i=outer v j ↔ i=j := (outer v).injective.eq_iff
@[simp] theorem ii {v} {i j : Reg} : inner v i=inner v j ↔ i=j := by simp [inner,bank]
@[simp] theorem io {v} (i j : Reg) : inner v i≠outer v j := outside' _ _
@[simp] theorem oi {v} (i j : Reg) : outer v i≠inner v j := outside _ _
@[simp] theorem ai {v} (i : Fin v) (j : Reg) : parameter i≠inner v j := (bank v).injective.ne (ip i j)
@[simp] theorem ao {v} (i : Fin v) (j : Reg) : parameter i≠outer v j := outside' _ _

theorem outerUpdate {v} (s : Store ((v+32)+32)) (i j : Reg) (w : List Bool) :
    Function.update s (outer v i) w (outer v j)=if j=i then w else s (outer v j) := by
  by_cases a : j=i <;> simp_all [Function.update_apply]

theorem innerUpdate {v} (s : Store ((v+32)+32)) (i j : Reg) (w : List Bool) :
    Function.update s (inner v i) w (inner v j)=if j=i then w else s (inner v j) := by
  by_cases a : j=i <;> simp_all [Function.update_apply]

theorem readOutside {v} (s : Store ((v+32)+32)) (i j : Reg) (w : List Bool) :
    Function.update s (inner v i) w (outer v j)=s (outer v j) := Function.update_of_ne (oi j i) _ _

def addresses (v : ℕ) (e : Fin 5 ↪ Reg) := e.trans (outer v)

def firstPair (v : ℕ) := addresses v ⟨![15,16,17,21,22],by decide⟩
def saveCap (v : ℕ) := addresses v ⟨![17,0,2,21,22],by decide⟩
def rowCap (v : ℕ) := addresses v ⟨![15,0,1,21,22],by decide⟩

def copyPivot (v : ℕ) := series [assign (outer v 15) (outer v 1),assign (outer v 16) (outer v 5),
  append (outer v 16) (outer v 5),Allocation.place (firstPair v) WordChunk.program,
  append (outer v 17) (outer v 2)]

def save (v : ℕ) := LocalOutput.run (saveCap v) (copyPivot v)

theorem copyWrites (v : ℕ) : (copyPivot v).writes=
    {outer v 15,outer v 16,outer v 17,outer v 21,outer v 22} := by
  have w : WordChunk.program.writes={0,2,3,4} := by decide
  ext j
  simp only [copyPivot,series,seq,skip,assign,append,Allocation.place,w,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_union,Finset.map_insert,Finset.map_singleton,Finset.notMem_empty]
  change (j=outer v 15 ∨ j=outer v 16 ∨ j=outer v 16 ∨
    (j=outer v 15 ∨ j=outer v 17 ∨ j=outer v 21 ∨ j=outer v 22) ∨ j=outer v 17 ∨ False) ↔ _
  tauto

theorem saveWrites (v : ℕ) : (save v).writes={outer v 2,outer v 15,outer v 16,outer v 17,outer v 21,outer v 22} := by
  rw [save,LocalOutput.writes,LocalOutput.touched,copyWrites,HornerProgram.cropWrites]
  ext j
  change j∈{outer v 15,outer v 16,outer v 17,outer v 21,outer v 22}∪{outer v 17,outer v 2,outer v 21,outer v 22} ↔ _
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto

theorem savePoly (v : ℕ) : Poly (save v) := LocalOutput.polynomial _ _
  (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) (poly_seq (append_poly _ _)
    (poly_seq (Allocation.polynomial _ WordChunk.polynomial) (poly_seq (append_poly _ _) poly_skip)))))

theorem saveStable (v : ℕ) : Stable (save v) := LocalOutput.bounded _ _ (by
  rw [copyWrites]; change outer v 0∉_; simp (disch := decide))

theorem saveValue {v} (s : Store ((v+32)+32)) : (save v).proc.result s (outer v 2)=
    WordChunk.padded (s (outer v 0)).length
      (WordChunk.padded (2*(s (outer v 5)).length) (s (outer v 1))++s (outer v 2)) := by
  let a := (append (outer v 16) (outer v 5)).proc.result
    ((assign (outer v 16) (outer v 5)).proc.result ((assign (outer v 15) (outer v 1)).proc.result s))
  let t := (Allocation.place (firstPair v) WordChunk.program).proc.result a
  have read := WordChunk.effect (firstPair v) a
  change t=Function.update (Function.update (Function.update (Function.update a (outer v 15)
    ((a (outer v 15)).drop (a (outer v 16)).length)) (outer v 17) (WordChunk.padded (a (outer v 16)).length (a (outer v 15))))
    (outer v 21) []) (outer v 22) [] at read
  have raw : (copyPivot v).proc.result s (outer v 17)=_ := show
      (copyPivot v).proc.result s (outer v 17)=WordChunk.padded (2*(s (outer v 5)).length) (s (outer v 1))++s (outer v 2) from by
    change (append (outer v 17) (outer v 2)).proc.result t (outer v 17)=_
    simp (disch := decide) [read,a,append,assign,outerUpdate,two_mul]
  have same := (copyPivot v).frame (outer v 0) (by rw [copyWrites]; simp (disch := decide)) s
  have clipped := LocalOutput.output (saveCap v) (copyPivot v) s
  change (save v).proc.result s (outer v 2)=WordChunk.padded ((copyPivot v).proc.result s (outer v 0)).length
    ((copyPivot v).proc.result s (outer v 17)) at clipped
  rw [same,raw] at clipped
  exact clipped

theorem paddedPrefix (xs ys : List Bool) (n : ℕ) (len : xs.length≤n) :
    WordChunk.padded n (xs++ys)=xs++WordChunk.padded (n-xs.length) ys := by
  induction xs generalizing n with
  | nil => simp
  | cons b xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at len
      simp [WordChunk.padded,ih n len]

end Ssc.D1.PivotTable


