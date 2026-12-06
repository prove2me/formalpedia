-- Prove2me | Definitions.hex_e7.hex_5b.Def_SscCoverRestrict
-- name    : SscCoverRestrict
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:35:39.897569+00:00
-- url     : https://prove2.me/theorems/e75bc6b1-0053-5db5-a1e7-79e1f82e175d
-- title:
--   Restriction of the incidence table
-- statement:
--   Filtering the input sets by a mask preserves precisely the covers contained in that mask.

import Definitions.hex_9b.hex_d0.Def_SscCoverMinimum
import Definitions.hex_d6.hex_be.Def_SscCoverStream

namespace Ssc.CoverRestrict

open D1 WordCode WordFunction WordRecords SetMask CoverQueryTask CoverTests TapeTask

variable {n m : ℕ}
def restricted (sets : Fin m→Finset (Fin n)) (C : Finset (Fin m)) (j : Fin C.card) := sets (C.orderEmbOfFin rfl j)

def matrix (m : ℕ) (data c : List Bool) :=
  let ids := WordSelection.table m (atBit c)
  arrayWords (tally m (atBit c)) (fun j=>entry data (entry ids j).length)
def subcontext (source c : List Bool) :=
  let m := (entry source 1).length
  rawWords (entry source 0) (natWord (tally m (atBit c))) (matrix m (entry source 2) c)

variable {b : ℕ} {m' : Store b→ℕ} {v c : Store b→List Bool}

noncomputable def matrixCode (M : Number m') (V : Routine v) (C : Routine c) :
    Routine (fun s=>matrix (m' s) (v s) (c s)) := by
  let ids := WordSelection.collect (SetMask.get (lift C) (headIndex b)) M
  let i := size (selectWord (lift ids) (headIndex b))
  apply (writeArray (selectWord (lift V) i) (ones C M)).convert
  intro s; simp only [matrix,Fin.tail_cons,Fin.cons_zero,lengthNat]; rfl

noncomputable def code (V : Routine v) (C : Routine c) : Routine (fun s=>subcontext (v s) (c s)) :=
  let m := size (arg V 1)
  triple (arg V 0) (ones C m) (matrixCode m (arg V 2) C)

theorem encodeIds (C : Finset (Fin m)) :
    WordSelection.table m (atBit (write C))=packed (fun j : Fin C.card=>natWord ((C.orderEmbOfFin rfl j).val)) := by
  have members : WordSelection.members m (atBit (write C))=C := SetMask.decoded C
  have ls := WordSelection.ordered m (atBit (write C))
  dsimp only at ls
  rw [members] at ls
  unfold WordSelection.table
  rw [←ls,List.map_map,←List.ofFn_eq_map]
  rfl

theorem correct (sets : Fin m→Finset (Fin n)) (C : Finset (Fin m)) :
    subcontext (context sets) (write C)=context (restricted sets C) := by
  have card : tally m (atBit (write C))=C.card := tallyCard _ C (by simp [written])
  simp only [subcontext,context,atZero,atOne,atTwo,lengthNat,matrix,card,encodeIds]
  apply congrArg (rawWords (natWord n) (natWord C.card))
  apply arrayEq
  intro j
  rw [show entry (packed (fun j : Fin C.card=>natWord ((C.orderEmbOfFin rfl j).val))) j.val=natWord ((C.orderEmbOfFin rfl j).val) from PackingScore.atIndex _ j,lengthNat]
  exact CoverMasks.rowEq sets _

theorem budget (sets : Fin m→Finset (Fin n)) (C : Finset (Fin m)) (r : ℕ) :
    CoverMinimum.budget (restricted sets C) r ↔ ∃T⊆C,covered sets T=Finset.univ ∧ T.card≤r := by
  classical
  let e := C.orderEmbOfFin rfl
  have eq (T : Finset (Fin C.card)) : covered sets (T.map e.toEmbedding)=covered (restricted sets C) T := by
    ext u
    simp only [covered,Finset.mem_biUnion,Finset.mem_map]
    constructor
    · rintro ⟨j,⟨a,h,ha⟩,u'⟩
      subst j
      exact ⟨a,h,u'⟩
    · rintro ⟨a,h,u'⟩
      exact ⟨e a,⟨a,h,rfl⟩,u'⟩
  constructor
  · rintro ⟨T,ok,num⟩
    refine ⟨T.map e.toEmbedding,?_,(eq T).trans ok,(Finset.card_map ..).le.trans num⟩
    intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi; exact C.orderEmbOfFin_mem rfl j
  · rintro ⟨T,sub,ok,num⟩
    let A := Finset.univ.filter (fun a : Fin C.card=>e a∈T)
    have restore : A.map e.toEmbedding=T := by
      ext i
      constructor
      · intro hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact (Finset.mem_filter.mp hj).2
      · intro hi
        have range : i∈Set.range e := by rw [Finset.range_orderEmbOfFin]; exact sub hi
        obtain ⟨j,hj⟩ := range
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [hj] using hi⟩,hj⟩
    refine ⟨A,(eq A).symm.trans (restore ▸ ok),?_⟩
    rw [←restore,Finset.card_map] at num; exact num

end Ssc.CoverRestrict


