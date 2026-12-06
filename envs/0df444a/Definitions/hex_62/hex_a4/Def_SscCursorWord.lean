-- Prove2me | Definitions.hex_62.hex_a4.Def_SscCursorWord
-- name    : SscCursorWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:15.189883+00:00
-- url     : https://prove2.me/theorems/62a472f1-4ca9-595e-85d8-f3cdfa202ccb
-- title:
--   Word representation of a successor query
-- statement:
--   Compute the candidate pivot mask and reject queries exceeding the size cutoff.

import Definitions.hex_5b.hex_8f.Def_SscFamilyCursor
import Definitions.hex_14.hex_2e.Def_SscCoverTests

namespace Ssc.CursorWord

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverTests

def bits (s : List Bool) (i : ℕ) := make s.length (fun j=>decide (j=i) || (atBit s j && decide (i<j)))
def allowed (ell : ℕ) (s : List Bool) (i : ℕ) := decide (i<s.length) && !atBit s i &&
  decide (tally s.length (atBit (bits s i))≤ell)
def request (ell : ℕ) (s : List Bool) (i : ℕ) := if allowed ell s i then bits s i else emptyMask s.length

def opt : Option ℕ→List Bool
  | .none => []
  | some i => natWord (i+1)

def choice (old : List Bool) (i : ℕ) (valid answer : Bool) :=
  if decide (old.length=0) && valid && answer then natWord (i+1) else old

def result (s picked : List Bool) : List Bool :=
  if picked.length=0 then [] else true::bits s (picked.length-1)

def packOpt {m : ℕ} : Option (Finset (Fin m))→List Bool
  | .none => []
  | some S => true::write S

variable {b : ℕ} {s x old : Store b→List Bool} {i ell : Store b→ℕ} {ok answer : Store b→Bool}

noncomputable def bitWord (S : Routine s) (I : Number i) : Routine (fun u=>bits (s u) (i u)) := by
  let j := headIndex b
  let f := disj (eqTest j (lift I)) (conj (get (lift S) j) (strict (lift I) j))
  apply (tab f (size S)).convert
  intro u; simp only [bits,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def goodWord (L : Number ell) (S : Routine s) (I : Number i) : Truth (fun u=>allowed (ell u) (s u) (i u)) :=
  conj (conj (strict I (size S)) (neg (get S I))) (leTest (ones (bitWord S I) (size S)) L)

noncomputable def reqWord (L : Number ell) (S : Routine s) (I : Number i) :
    Routine (fun u=>request (ell u) (s u) (i u)) :=
  whenTrue (goodWord L S I) (bitWord S I) (noneSelected (size S))

def chooseWord (X : Routine old) (I : Number i) (V : Truth ok) (A : Truth answer) :
    Routine (fun u=>choice (old u) (i u) (ok u) (answer u)) :=
  whenTrue (conj (conj (eqTest (size X) (constant 0)) V) A) (plus I (constant 1)) X

noncomputable def finishWord (S : Routine s) (X : Routine x) : Routine (fun u=>result (s u) (x u)) := by
  apply (whenTrue (eqTest (size X) (constant 0)) (literal [])
    (join (literal [true]) (bitWord S (ChildMembership.minus (size X) (constant 1))))).convert
  intro u; simp only [result,decide_eq_true_eq,List.cons_append,List.nil_append]

theorem bitsEq {m : ℕ} (S : Finset (Fin m)) (i : ℕ) : bits (write S) i=write (FamilyCursor.pivot S i) := by
  unfold bits; rw [show (write S).length=m by simp [write]]
  apply same
  intro j
  apply Bool.eq_iff_iff.mpr
  simp [written,FamilyCursor.pivotMem,and_comm]

theorem allowedEq {m : ℕ} (S : Finset (Fin m)) (ell i : ℕ) :
    allowed ell (write S) i=true ↔ ∃ j : Fin m,j.val=i ∧ j∉S ∧ (FamilyCursor.pivot S i).card≤ell := by
  simp only [allowed,bitsEq,show (write S).length=m by simp [write],cardEq,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,off⟩,card⟩
    let j : Fin m := ⟨i,h⟩
    have raw := written S j
    refine ⟨j,rfl,?_,card⟩
    intro mem
    have yes : atBit (write S) i=true := raw.trans (decide_eq_true mem)
    simp [yes] at off
  · rintro ⟨j,rfl,off,size⟩
    exact ⟨⟨j.isLt,(written S j).trans (decide_eq_false off)⟩,size⟩

def candidate {m : ℕ} (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :=
  if allowed ell (write S) i then FamilyCursor.pivot S i else ∅

theorem smallCandidate {m : ℕ} (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) : (candidate ell S i).card≤ell := by
  unfold candidate
  split
  · rename_i good; obtain ⟨_,_,_,card⟩ := (allowedEq ..).1 good; exact card
  · simp

theorem askEq {m : ℕ} (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) : request ell (write S) i=write (candidate ell S i) := by
  unfold request candidate
  split
  · exact bitsEq S i
  · rw [show (write S).length=m by simp [write],emptyEq]

theorem accepted {m : ℕ} (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :
    (allowed ell (write S) i && decide (candidate ell S i∈F))=FamilyCursor.test (small F ell) S i := by
  apply Bool.eq_iff_iff.mpr
  by_cases valid : allowed ell (write S) i=true
  · obtain ⟨j,rfl,off,card⟩ := (allowedEq ..).1 valid
    simp [valid,candidate,FamilyCursor.test,j.isLt,off,small,card]
  · have off : allowed ell (write S) i=false := Bool.eq_false_iff.mpr valid
    simp only [off,Bool.false_and,Bool.false_eq_true,false_iff]
    by_cases inside : i<m
    · intro hit
      let j : Fin m := ⟨i,inside⟩
      obtain ⟨off,sel⟩ := (FamilyCursor.testAt (small F ell) S j).1 hit
      exact valid ((allowedEq ..).2 ⟨j,rfl,off,(Finset.mem_filter.mp sel).2⟩)
    · simp [FamilyCursor.test,inside]

theorem chose {m : ℕ} (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :
    let check := FamilyCursor.test (small F ell) S
    choice (opt (FamilyCursor.first check i)) i (allowed ell (write S) i) (decide (candidate ell S i∈F))=
      opt (FamilyCursor.first check (i+1)) := by
  intro check
  have same := accepted F ell S i
  change (_ && _)=check i at same
  cases old : FamilyCursor.first check i with
  | none =>
    simp only [FamilyCursor.first,old,choice,opt,List.length_nil,decide_true,Bool.true_and,same]
    cases check i <;> rfl
  | some j => simp [FamilyCursor.first,old,choice,opt,lengthNat]

theorem ended {m : ℕ} (F : Family m) (ell : ℕ) (S : Finset (Fin m)) :
    let check := FamilyCursor.test (small F ell) S
    result (write S) (opt (FamilyCursor.first check (m+1)))=packOpt (FamilyCursor.next (small F ell) S) := by
  intro check
  have stop : check m=false := by simp [check,FamilyCursor.test]
  cases h : FamilyCursor.first check m with
  | none =>
    change result _ (opt (FamilyCursor.first check (m+1)))=packOpt ((FamilyCursor.first check m).map _)
    simp [FamilyCursor.first,h,stop,opt,result,packOpt]
  | some j =>
    change result _ (opt (FamilyCursor.first check (m+1)))=packOpt ((FamilyCursor.first check m).map _)
    simp [FamilyCursor.first,h,opt,result,packOpt,lengthNat,bitsEq]

end Ssc.CursorWord


