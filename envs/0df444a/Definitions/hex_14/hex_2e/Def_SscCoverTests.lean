-- Prove2me | Definitions.hex_14.hex_2e.Def_SscCoverTests
-- name    : SscCoverTests
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:40.221766+00:00
-- url     : https://prove2.me/theorems/142e7c2e-b8f4-5f52-a994-755379670b6b
-- title:
--   Canonicality test requests
-- statement:
--   Generate exactly the smaller-size tests and the fixed-prefix lexicographic tests from a candidate mask.

import Definitions.hex_e9.hex_b7.Def_SscCoverQueryTask
import Definitions.hex_b2.hex_82.Def_SscChildMembership

namespace Ssc.CoverTests

open D1 WordCode WordFunction SetMask CoverMasks CoverQueryTask TapeTask

structure Test (n m : ℕ) where
  window : Finset (Fin n)
  allowed : Finset (Fin m)
  quota : ℕ

def serialize {n m} (test : Test n m) := request test.window test.allowed test.quota
def emptyTest (n m : ℕ) : Test n m := ⟨∅,∅,1⟩

def atNumber {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) : Test n m :=
  let X := covered sets S
  let pool := CoverOracle.eligible sets X
  if z<S.card then ⟨X,pool,z⟩ else
    if hi : z-S.card<m then
      let i : Fin m := ⟨z-S.card,hi⟩
      let P := CoverOracle.fixedPrefix S i
      if i∉S ∧ sets i⊆X ∧ P.card≤S.card then
        ⟨X\covered sets P,pool.filter (fun j=>i<j),S.card-P.card⟩ else emptyTest n m
    else emptyTest n m

def prefixMask (m i : ℕ) (s : List Bool) := make m (fun j=>decide (j=i) || (atBit s j && decide (j < i)))
def later (m i : ℕ) (x : List Bool) := make m (fun j=>atBit x j && decide (i<j))
def emptyMask (n : ℕ) := make n (fun _=>false)
def prefixSize (m i : ℕ) (s : List Bool) := tally m (atBit (prefixMask m i s))

noncomputable def generate (n m : ℕ) (data s : List Bool) (z : ℕ) :=
  let X := united n m data s
  let pool := eligible n m data X
  let count := tally m (atBit s)
  let i := z-count
  let P := prefixMask m i s
  if z<count then rawWords X pool (natWord z)
  else if decide (i<m) && !atBit s i && contained n (row data i) X && decide (prefixSize m i s≤count)
  then rawWords (minus n X (united n m data P)) (later m i pool) (natWord (count-prefixSize m i s))
  else rawWords (emptyMask n) (emptyMask m) (natWord 1)

variable {b : ℕ} {m n i z : Store b→ℕ} {s d : Store b→List Bool}

def strict {a c : Store b→ℕ} (A : Number a) (B : Number c) : Truth (fun u=>decide (a u<c u)) :=
  leTest (plus A (constant 1)) B

noncomputable def selectPrefix (M : Number m) (I : Number i) (S : Routine s) :
    Routine (fun u=>prefixMask (m u) (i u) (s u)) := by
  let j := headIndex b
  let F := disj (eqTest j (lift I)) (conj (get (lift S) j) (strict j (lift I)))
  apply (tab F M).convert
  intro u; simp only [prefixMask,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def selectLater (M : Number m) (I : Number i) (S : Routine s) :
    Routine (fun u=>later (m u) (i u) (s u)) := by
  let j := headIndex b
  apply (tab (conj (get (lift S) j) (strict (lift I) j)) M).convert
  intro u; simp only [later,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def noneSelected (N : Number n) : Routine (fun u=>emptyMask (n u)) :=
  tab (f:=fun _=>false) (literal [false]) N

def triple {x y z : Store b→List Bool} (X : Routine x) (Y : Routine y) (Z : Routine z) :
    Routine (fun u=>rawWords (x u) (y u) (z u)) :=
  framedWord X (framedWord Y (framedWord Z (literal [])))

noncomputable def question (N : Number n) (M : Number m) (D : Routine d) (S : Routine s) (Z : Number z) :
    Routine (fun u=>generate (n u) (m u) (d u) (s u) (z u)) := by
  let X := unionWord N M D S
  let pool := poolWord N M D X
  let count := ones S M
  let I := ChildMembership.minus Z count
  let P := selectPrefix M I S
  let card := ones P M
  let good := conj (conj (conj (strict I M) (neg (get S I))) (subsetWord N (indexWord D I) X)) (leTest card count)
  let yes := triple (minusWord N X (unionWord N M D P)) (selectLater M I pool) (ChildMembership.minus count card)
  let no := triple (noneSelected N) (noneSelected M) (constant 1)
  apply (whenTrue (strict Z count) (triple X pool Z) (whenTrue good yes no)).convert
  intro u; simp only [generate,prefixSize,decide_eq_true_eq]
  congr! 9

theorem emptyEq (n : ℕ) : emptyMask n=write (∅:Finset (Fin n)) := by apply same; simp
theorem prefixEq {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : prefixMask m i.val (write S)=write (CoverOracle.fixedPrefix S i) := by
  apply same
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [written,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,CoverOracle.fixedPrefix,Finset.mem_insert,Finset.mem_filter]
  exact or_congr Fin.ext_iff.symm Iff.rfl

theorem laterEq {m : ℕ} (J : Finset (Fin m)) (i : Fin m) :
    later m i.val (write J)=write (J.filter (fun j=>i<j)) := by
  apply same
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [written,Bool.and_eq_true,decide_eq_true_eq,Finset.mem_filter]
  rfl

theorem cardEq {m : ℕ} (S : Finset (Fin m)) : tally m (atBit (write S))=S.card :=
  tallyCard _ S (fun i=>by simp [written])

theorem correct {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :
    generate n m (matrix sets) (write S) z=serialize (atNumber sets S z) := by
  let X := covered sets S
  let J := CoverOracle.eligible sets X
  simp only [generate,unionEq,pool,cardEq]
  by_cases smaller : z<S.card
  · simp [smaller,atNumber,serialize,request]
  rw [if_neg smaller]
  by_cases hi : z-S.card<m
  · let i : Fin m := ⟨z-S.card,hi⟩
    let P := CoverOracle.fixedPrefix S i
    let ok := i∉S ∧ sets i⊆X ∧ P.card≤S.card
    have req : atNumber sets S z=(if ok then ⟨X\covered sets P,J.filter (fun j=>i<j),S.card-P.card⟩ else emptyTest n m) := by
      simp only [atNumber,if_neg smaller,dif_pos hi,ok,X,P,J,i]
    have condition : (decide (i.val<m) && !decide (i∈S) && decide (sets i⊆X) && decide (P.card≤S.card))=true ↔ ok := by
      simp [ok,i.isLt,and_assoc]
    rw [req]
    change (if (decide (i.val<m) && !atBit (write S) i.val && contained n (row (matrix sets) i.val) (write X) &&
        decide (prefixSize m i.val (write S)≤S.card)) then
      rawWords (minus n (write X) (united n m (matrix sets) (prefixMask m i.val (write S))))
        (later m i.val (write J)) (natWord (S.card-prefixSize m i.val (write S))) else _)=_
    simp only [written,rowEq,containedEq,prefixSize,prefixEq,cardEq,unionEq,difference,laterEq]
    by_cases good : ok
    · rw [if_pos (condition.mpr good),if_pos good]; rfl
    · rw [if_neg (fun yes=>good (condition.mp yes)),if_neg good]
      simp [serialize,emptyTest,request,emptyEq]
  · simp [atNumber,smaller,hi,emptyEq,serialize,emptyTest,request]

end Ssc.CoverTests


