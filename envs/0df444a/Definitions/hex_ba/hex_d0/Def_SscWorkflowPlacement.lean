-- Prove2me | Definitions.hex_ba.hex_d0.Def_SscWorkflowPlacement
-- name    : SscWorkflowPlacement
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:35.614029+00:00
-- url     : https://prove2.me/theorems/bad00354-197b-5f8c-a6fe-02d1181d6db4
-- title:
--   Embedding a machine routine in a larger stack bank
-- statement:
--   Relocation preserves each executed instruction and changes only the addresses it operates on. The resulting space bound includes the retained caller data.

import Definitions.hex_1f.hex_a4.Def_SscWorkflowRoutines
import Definitions.hex_d8.hex_67.Def_SscWordAllocation

namespace Ssc.StackCode.Workflow

open WordCode OAI.Algorithms.SubexponentialSAT

private theorem overwrite {k m} (e : Fin k ↪ Fin m) (bank : Banks m) (s : Banks k) (i : Fin k) (word : List Bool) :
    Allocation.overlay e bank (Function.update s i word)=Function.update (Allocation.overlay e bank s) (e i) word := by
  funext j
  by_cases present : ∃x,e x=j
  · obtain ⟨x,rfl⟩ := present
    by_cases eq : x=i
    · subst x; simp
    · simp [eq,e.injective.ne eq]
  · have ne : j≠e i := fun h=>present ⟨i,h.symm⟩
    rw [Function.update_of_ne ne,Allocation.away _ _ _ _ present,Allocation.away _ _ _ _ present]

theorem memory {k m} (e : Fin k ↪ Fin m) (bank : Banks m) (s : Banks k) :
    (pack (Allocation.overlay e bank s)).length≤(pack bank).length+(pack s).length := by
  classical
  let slots := Finset.univ.map e
  let used := fun i=>(Allocation.overlay e bank s i).length
  have inside : slots.sum used=∑ i,(s i).length := by simp [slots,used,Finset.sum_map]
  have outside : (Finset.univ\slots).sum used=(Finset.univ\slots).sum (fun i=>(bank i).length) := by
    apply Finset.sum_congr rfl
    intro j hj
    have missing := (Finset.mem_sdiff.mp hj).2
    have away : ¬∃i,e i=j := by rintro ⟨i,rfl⟩; exact missing (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    exact congrArg List.length (Allocation.away _ _ _ _ away)
  have smaller : (Finset.univ\slots).sum (fun i=>(bank i).length) ≤ ∑ i,(bank i).length :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have total := Finset.sum_sdiff (f:=used) (Finset.subset_univ slots)
  rw [inside,outside] at total
  simp only [BitControl.wordSize]
  change m+(∑ i : Fin m,used i) ≤ (m+∑ i : Fin m,(bank i).length)+(k+∑ i : Fin k,(s i).length)
  rw [←total]
  omega

def relocate {k m Q} (e : Fin k ↪ Fin m) (code : Program k Q) : Program m Q := fun q=>
  match code q with
  | .halt => .halt
  | .jump j => .jump j
  | .access i op => .access (e i) op

private def embed {k m Q} (e : Fin k ↪ Fin m) (bank : Banks m) (x : Q×Banks k) : Q×Banks m :=
  (x.1,Allocation.overlay e bank x.2)

private theorem mappedAct {k m Q} (e : Fin k ↪ Fin m) (bank : Banks m) (s : Banks k) (i : Fin k) (op : Op Q) :
    act (e i) op (Allocation.overlay e bank s)=embed e bank (act i op s) := by
  cases op <;> simp [act,embed,overwrite]

private theorem mappedStep {k m Q} (e : Fin k ↪ Fin m) (bank : Banks m) (p : Program k Q) {x y}
    (ok : exec p x=some y) : exec (relocate e p) (embed e bank x)=some (embed e bank y) := by
  obtain ⟨q,s⟩ := x
  cases h : p q with
  | halt => simp [exec,h] at ok
  | jump j =>
    have eq : (j,s)=y := by simpa [exec,h] using ok
    subst y; simp [embed,exec,relocate,h]
  | access i op =>
    have eq : act i op s=y := by simpa [exec,h] using ok
    subst y
    simpa only [exec,embed,relocate,h] using congrArg some (mappedAct e bank s i op)

theorem mappedRun {k m Q B n} (e : Fin k ↪ Fin m) (bank : Banks m) {p : Program k Q} {x y}
    (tr : Run p B x n y) : Run (relocate e p) ((pack bank).length+B) (embed e bank x) n (embed e bank y) := by
  have fits (s : Banks k) (h : (pack s).length≤B) : (pack (Allocation.overlay e bank s)).length≤(pack bank).length+B :=
    (memory e bank s).trans (Nat.add_le_add_left h _)
  induction tr with
  | stop x h => exact .stop _ (fits x.2 h)
  | next h step tail ih => exact .next (fits _ h) (mappedStep _ _ _ step) ih

/-- Renaming a routine only changes the stack addresses in its finite instruction table. -/
def place {k m} (e : Fin k ↪ Fin m) (p : Routine k) : Routine m where
  State := p.State
  code := relocate e p.code
  entry := p.entry

theorem placed {k m B t} (e : Fin k ↪ Fin m) (p : Routine k) (bank : Banks m) (out : Banks k)
    (run : p.Returns B (bank ∘ e) t out) :
    (place e p).Returns ((pack bank).length+B) bank t (Allocation.overlay e bank out) := by
  obtain ⟨q,halt,body⟩ := run
  refine ⟨q,by change (relocate e p.code) q=.halt; simp [relocate,halt],?_⟩
  change Run (relocate e p.code) ((pack bank).length+B) (p.entry,bank) t (q,Allocation.overlay e bank out)
  simpa only [embed,Allocation.overlaySource] using mappedRun e bank body

def bankMap {v V} (e : Fin v ↪ Fin V) : Fin (v+3) ↪ Fin (V+3) := ⟨Allocation.stackMap e,Allocation.injective e⟩

open ListRegisterProgram (port temp wordStore)

theorem restricted {v V} (e : Fin v ↪ Fin V) (s : Store V) : wordStore s ∘ bankMap e=wordStore (s ∘ e) := by
  funext i
  refine Fin.addCases (m:=v) (n:=3) (fun j=>?_) (fun j=>?_) i
  · change wordStore s (Allocation.stackMap e (port j))=wordStore (s ∘ e) (port j)
    simp
  · change wordStore s (Allocation.stackMap e (temp v j))=wordStore (s ∘ e) (temp v j)
    simp

theorem overlaid {v V} (e : Fin v ↪ Fin V) (s : Store V) (z : Store v) :
    Allocation.overlay (bankMap e) (wordStore s) (wordStore z)=wordStore (Allocation.overlay e s z) := by
  funext i
  refine Fin.addCases (m:=V) (n:=3) (fun j=>?_) (fun j=>?_) i
  · change Allocation.overlay (bankMap e) (wordStore s) (wordStore z) (port j)=wordStore _ (port j)
    rw [ListRegisterProgram.wordStore_port]
    by_cases hit : ∃a,e a=j
    · obtain ⟨a,rfl⟩ := hit
      rw [show port (e a)=bankMap e (port a) from (Allocation.logical e a).symm,Allocation.atPort,Allocation.atPort,ListRegisterProgram.wordStore_port]
    · have absent : ¬∃i,bankMap e i=port j := by
        rintro ⟨i,h⟩; revert h
        refine Fin.addCases (m:=v) (n:=3) (fun a=>?_) (fun a=>?_) i
        · change Allocation.stackMap e (port a)=port j → False
          exact fun h=>hit ⟨a,by simpa using h⟩
        · change Allocation.stackMap e (temp v a)=port j → False; simp
      rw [Allocation.away _ _ _ _ absent,Allocation.away _ _ _ _ hit,ListRegisterProgram.wordStore_port]
  · change Allocation.overlay (bankMap e) (wordStore s) (wordStore z) (temp V j)=wordStore _ (temp V j)
    rw [show temp V j=bankMap e (temp v j) from (Allocation.scratch e j).symm,Allocation.atPort]
    simp [bankMap]

theorem wordPlaced {v V B t} (e : Fin v ↪ Fin V) (p : Routine (v+3)) (s : Store V) (out : Store v)
    (run : p.Returns B (wordStore (s ∘ e)) t (wordStore out)) :
    (place (bankMap e) p).Returns ((pack (wordStore s)).length+B) (wordStore s) t
      (wordStore (Allocation.overlay e s out)) := by
  rw [←restricted] at run
  simpa only [overlaid] using placed (bankMap e) p (wordStore s) (wordStore out) run

end Ssc.StackCode.Workflow


