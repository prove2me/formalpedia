-- Prove2me | Definitions.hex_60.hex_64.Def_SscHamCompetitor
-- name    : SscHamCompetitor
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:37:35.495392+00:00
-- url     : https://prove2.me/theorems/60642dd6-d867-5bcb-8e13-256b5b88f5e4
-- title:
--   Comparing partial matchings on the same boundary
-- statement:
--   Combinatorial ranks represent all competing edge subsets of the required size.

import Definitions.hex_89.hex_cf.Def_SscHamColorGraph
import Definitions.hex_84.hex_ea.Def_SscBlockChoice

namespace Ssc.HamCompetitor

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask CoverMasks HamMasks

def equalSets (n : ℕ) (a b : List Bool) := contained n a b && contained n b a
def before (m : ℕ) (s v : List Bool) := decide (0<tally m (fun i=>atBit v i && !atBit s i &&
  decide (tally i (fun j=>decide (atBit v j≠atBit s j))=0)))
def bad (ctx s v cols : List Bool) :=
  let n := nSize ctx
  valid ctx v && equalSets n (endpoints ctx v false) (endpoints ctx s false) &&
    equalSets n (endpoints ctx v true) (endpoints ctx s true) && before (mSize ctx) s v &&
    HamColorGraph.good ctx s v cols
def mask (m k : ℕ) (w : List Bool) :=
  let decoded := UnrankWord.decoded (threeWords (natWord m) (natWord k) w)
  make m (atBit decoded)

attribute [local irreducible] UnrankWord.decoded
variable {b : ℕ} {c a v w : Store b→List Bool} {m n : Store b→ℕ} {p q : Store b→Bool}
noncomputable def equalCode (N : Number n) (A : Routine a) (V : Routine v) : Truth (fun s=>equalSets (n s) (a s) (v s)) :=
  conj (subsetWord N A V) (subsetWord N V A)
def diff (P : Truth p) (Q : Truth q) : Truth (fun s=>decide (p s≠q s)) := by
  apply (whenTrue P (neg Q) Q).convert
  intro s;cases h : p s <;> cases k : q s <;> simp [h,k]
noncomputable def beforeCode (M : Number m) (S : Routine a) (V : Routine v) : Truth (fun s=>before (m s) (a s) (v s)) := by
  let i := headIndex b
  let j := headIndex (b+1)
  let atI := conj (get (lift V) i) (neg (get (lift S) i))
  let prior := none (diff (get (lift (lift V)) j) (get (lift (lift S)) j)) i
  apply (any (conj atI prior) M).convert
  intro s; simp only [before,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def badCode (C : Routine c) (A : Routine a) (V : Routine v) (W : Routine w) :
    Truth (fun s=>bad (c s) (a s) (v s) (w s)) :=
  let n := nCode C
  let sameEnds (to_ : Bool) := equalCode n (endCode C V to_) (endCode C A to_)
  conj (conj (conj (conj (validCode C V) (sameEnds false)) (sameEnds true)) (beforeCode (mCode C) A V)) (HamColorGraph.check C A V W)
noncomputable def maskCode (alu : BinaryMagnitude.Sound) (M : Number m) (K : Number n) (W : Routine w) :
    Routine (fun s=>mask (m s) (n s) (w s)) := by
  let value : Routine (fun s=>UnrankWord.decoded (threeWords (natWord (m s)) (natWord (n s)) (w s))) :=
    compose (UnrankWord.decoder alu) (Fin.cases M (Fin.cases K (Fin.cases W (fun j=>Fin.elim0 j))))
  apply (tab (get (lift value) (headIndex b)) M).convert
  intro x;simp only [mask,Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem maskEq (m k : ℕ) (w : List Bool) : mask m k w=write (BlockChoice.take m k w) := by
  apply same
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,BlockChoice.take,CoverPiece.memRead]

theorem equals {m : ℕ} (S T : Finset (Fin m)) : equalSets m (write S) (write T)=decide (S=T) := by
  simp only [equalSets,containedEq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact le_antisymm_iff.symm

theorem lex {m : ℕ} (S T : Finset (Fin m)) : before m (write S) (write T)=true ↔ ∃i,CoverOracle.earlierAt S T i := by
  simp only [before,decide_eq_true_eq,tallyPos,Bool.and_eq_true,written,Bool.not_eq_true',decide_eq_false_iff_not,tallyZero]
  apply exists_congr
  intro i
  change ((i∈T ∧ i∉S) ∧ (∀j : Fin i.val,¬atBit (write T) j.val≠atBit (write S) j.val)) ↔ _
  constructor
  · rintro ⟨⟨a,b⟩,same⟩;refine ⟨a,b,?_⟩
    intro j hj
    have h := same ⟨j.val,hj⟩
    have bits : atBit (write T) j.val=atBit (write S) j.val := not_not.mp h
    rw [written,written] at bits
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp bits
  · rintro ⟨a,b,all_⟩;refine ⟨⟨a,b⟩,?_⟩
    intro p
    let j : Fin m := ⟨p.val,p.isLt.trans i.isLt⟩
    change ¬atBit (write T) j.val≠atBit (write S) j.val
    rw [written,written,not_not]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using all_ j p.isLt

end Ssc.HamCompetitor


