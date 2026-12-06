-- Prove2me | Definitions.hex_cf.hex_8f.Def_SscPointwise
-- name    : SscPointwise
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:58.383968+00:00
-- url     : https://prove2.me/theorems/cf8f50b1-a784-5186-b6c2-168ad518fa2d
-- title:
--   Pointwise vector arithmetic
-- statement:
--   The streaming coefficient routine exposes fixed operand and result ports, protects its parameter words, and bounds the result even on malformed data.

import Definitions.hex_72.hex_88.Def_SscCoefficientRows
import Definitions.hex_ee.hex_2b.Def_SscLocalOutput

namespace Ssc.D1.Pointwise

open WordCode WordCode.Block WordCode.Resources WordRing CoefficientProgram

def header (v : ℕ) : Word v := series [
  assign (localPort v 6) (localPort v 0), assign (localPort v 7) (localPort v 1),
  assign (localPort v 10) (localPort v 4), clear (localPort v 2)]

def fields {v} (K : Kernel v) (op : Op) : Word v := seq (header v) (mapFields K op)

def ports (v : ℕ) : Fin 5 ↪ Fin (v+32) :=
  (⟨![2,0,14,11,12], by decide⟩ : Fin 5 ↪ Fin 32).trans (localPort v)

def code {v} (K : Kernel v) (op : Op) : Word v := LocalOutput.run (ports v) (fields K op)

theorem localSafe {v} (K : Kernel v) (op : Op) (j : Fin 32)
    (h2 : j≠2) (h6 : j≠6) (h7 : j≠7) (h8 : j≠8) (h9 : j≠9)
    (h10 : j≠10) (h11 : j≠11) (h12 : j≠12) (h13 : j≠13) :
    localPort v j∉(fields K op).writes := by
  simp [fields,header,series,seq,skip,assign,clear,mapFields,times,
    roundFree K op j h2 h6 h7 h8 h9 h11 h12 h13,h2,h6,h7,h10]

theorem internalSafe {v} (K : Kernel v) (op : Op) (j : Fin v) (inside : j∈K.settings) :
    internal v j∉(fields K op).writes := by
  simp [fields,header,series,seq,skip,assign,clear,mapFields,times,CoefficientProgram.round,append,harvestSettings K op j inside]

private theorem modified {v} (K : Kernel v) (op : Op) :
    (code K op).writes=(fields K op).writes∪{localPort v 2,localPort v 14,localPort v 11,localPort v 12} := by
  rw [code,LocalOutput.writes]
  have footprint : WordChunk.program.writes={0,2,3,4} := by decide
  simp only [LocalOutput.touched,LocalOutput.crop,Allocation.place,footprint,Finset.map_insert,Finset.map_singleton]
  rfl

def configuration {v} (K : Kernel v) : Finset (Fin (v+32)) :=
  insert (localPort v 3) (insert (localPort v 4) (K.settings.map (internal v)))

theorem notSettings {v} (K : Kernel v) (j : Fin 32) (a : j≠3) (b : j≠4) :
    localPort v j∉configuration K := by simp [configuration,a,b,Finset.mem_map]

def kernel {v} (K : Kernel v) : Kernel (v+32) where
  left := localPort v 0
  right := localPort v 1
  output := localPort v 14
  separate := (localPort v).injective.ne (by decide)
  settings := configuration K
  leftFree := notSettings K _ (by decide) (by decide)
  rightFree := notSettings K _ (by decide) (by decide)
  code := code K
  settingsSafe op j hj := by
    rw [modified]
    rcases Finset.mem_insert.mp hj with h|h
    · subst j
      simp (disch := decide) [localSafe]
    rcases Finset.mem_insert.mp h with h|h
    · subst j
      simp (disch := decide) [localSafe]
    obtain ⟨i,inside,rfl⟩ := Finset.mem_map.mp h
    simp [internalSafe K op i inside]
  time op := LocalOutput.polynomial _ _ (poly_seq (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
    (poly_seq (assign_poly _ _) (poly_seq (clear_poly _) poly_skip)))) (mapPoly K op))
  space op := LocalOutput.bounded _ _ (localSafe K op 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide))

def words {A n} (enc : A→List Bool) (x : Vector A n) := x.toList.flatMap enc

theorem wordList {A n} (enc : A→List Bool) (x : Vector A n) :
    words enc x=(List.finRange n).flatMap (fun i=>enc (x.get i)) := by
  have eq : x.toList=(List.finRange n).map (fun i=>x.get i) := calc
    x.toList=(Vector.ofFn (fun i : Fin n=>x[i.val])).toList := by rw [Vector.ofFn_getElem]
    _ = _ := Vector.toList_ofFn.trans List.ofFn_eq_map
  simp only [words,eq,List.flatMap_map,Function.comp_def]

theorem length {A n w} (enc : A→List Bool) (fixed : ∀ a,(enc a).length=w) (x : Vector A n) :
    (words enc x).length=n*w := by
  have count (as : List A) : (as.flatMap enc).length=as.length*w := by
    induction as with
    | nil => simp
    | cons a as h => simp [fixed,h,Nat.succ_mul,Nat.add_comm]
  simpa [words] using count x.toList

def arrayOp {A m} (op : A→A→A) (x y : Vector A m) : Vector A m :=
  Vector.ofFn (fun i => op (x.get i) (y.get i))

def algebra {A} (ops : RingCode A) (n : ℕ) : RingCode (Vector A n) :=
  ⟨Vector.replicate n ops.zero,arrayOp ops.add,arrayOp ops.sub,arrayOp ops.mul⟩

end Ssc.D1.Pointwise


