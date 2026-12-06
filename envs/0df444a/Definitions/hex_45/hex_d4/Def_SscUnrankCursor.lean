-- Prove2me | Definitions.hex_45.hex_d4.Def_SscUnrankCursor
-- name    : SscUnrankCursor
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:37.872966+00:00
-- url     : https://prove2.me/theorems/45d4d22e-e4e0-5fc2-9cb0-303bbdca9954
-- title:
--   Decoding the rank of a fixed-size subset
-- statement:
--   Read the colex rank from high positions down to obtain the membership bitmap.

import Definitions.hex_ac.hex_0a.Def_SscSubsetCode
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.List.Range

namespace Ssc.UnrankCursor

structure Acc where
  quota : ℕ
  rank : ℕ
  suffix : List Bool
  deriving DecidableEq

def move (i : ℕ) (a : Acc) : Acc :=
  if 0<a.quota ∧ i.choose a.quota≤a.rank then
    ⟨a.quota-1,a.rank-i.choose a.quota,true::a.suffix⟩
  else ⟨a.quota,a.rank,false::a.suffix⟩

def finish : ℕ→Acc→Acc
  | 0,a => a
  | n+1,a => finish n (move n a)

def seen (n : ℕ) (a : Acc) : ℕ→Acc
  | 0 => a
  | i+1 => move (n-i-1) (seen n a i)

theorem bounded (n : ℕ) (a : Acc) (i : ℕ) :
    (seen n a i).quota≤a.quota ∧ (seen n a i).rank≤a.rank ∧ (seen n a i).suffix.length=a.suffix.length+i := by
  induction i with
  | zero => simp [seen]
  | succ i ih => simp only [seen,move]; split <;> simp_all <;> omega

theorem continuation (n : ℕ) (a : Acc) (i : ℕ) (within : i≤n) :
    finish (n-i) (seen n a i)=finish n a := by
  induction i with
  | zero => simp [seen]
  | succ i ih =>
    have old := ih (by omega)
    have eq : n-i=(n-(i+1))+1 := by omega
    rw [eq,finish] at old
    simpa only [seen,Nat.sub_add_eq] using old

theorem completed (n : ℕ) (a : Acc) : seen n a n=finish n a := by simpa [finish] using continuation n a n le_rfl

def bitmap (n : ℕ) (S : Finset ℕ) := (List.range n).map (fun j=>decide (j∈S))

theorem bitmapLast (n : ℕ) (S : Finset ℕ) : bitmap (n+1) S=bitmap n S++[decide (n∈S)] := by simp [bitmap,List.range_succ]

theorem belowLast (n : ℕ) (S : Finset ℕ) : bitmap n (S.erase n)=bitmap n S := by
  apply List.map_congr_left
  intro j hj
  have ne := Nat.ne_of_lt (List.mem_range.mp hj)
  simp [ne]

theorem zeroQuota (n : ℕ) (tail : List Bool) :
    (finish n ⟨0,0,tail⟩).suffix=bitmap n ∅++tail := by
  induction n generalizing tail with
  | zero => rfl
  | succ n ih => simp [finish,move,bitmapLast,ih]

theorem readRank (bound : ∀(n k : ℕ) (T : Finset ℕ),T⊆Finset.range n → T.card=k → subsetRank n k T<n.choose k)
    (n k : ℕ) (S : Finset ℕ) (inside : S⊆Finset.range n) (card : S.card=k) (tail : List Bool) :
    (finish n ⟨k,subsetRank n k S,tail⟩).suffix=bitmap n S++tail := by
  induction n generalizing k S tail with
  | zero =>
    have empty : S=∅ := Finset.subset_empty.mp (by simpa using inside)
    subst S; simp [finish,bitmap]
  | succ n ih =>
    cases k with
    | zero =>
      have empty := Finset.card_eq_zero.mp card
      subst S
      simpa [subsetRank] using zeroQuota (n+1) tail
    | succ k =>
      by_cases hit : n∈S
      · have sub : S.erase n⊆Finset.range n := by
          intro j hj; obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
          have high := Finset.mem_range.mp (inside mem)
          exact Finset.mem_range.mpr (by omega)
        have size : (S.erase n).card=k := by rw [Finset.card_erase_of_mem hit,card]; omega
        simp only [finish,subsetRank,if_pos hit]
        rw [move,if_pos (show 0<k+1 ∧ n.choose (k+1)≤n.choose (k+1)+subsetRank n k (S.erase n) from ⟨by omega,by omega⟩)]
        simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel,ih k (S.erase n) sub size,belowLast,bitmapLast,
          decide_eq_true hit,List.append_assoc,List.cons_append,List.nil_append]
      · have sub : S⊆Finset.range n := by
          intro j hj
          have high := Finset.mem_range.mp (inside hj)
          have ne : j≠n := fun eq=>hit (eq ▸ hj)
          exact Finset.mem_range.mpr (by omega)
        have rank := bound _ _ S sub card
        simp only [finish,subsetRank,if_neg hit]
        rw [move,if_neg (show ¬(0<k+1 ∧ n.choose (k+1)≤subsetRank n (k+1) S) by omega)]
        simp only [ih (k+1) S sub card,bitmapLast,decide_eq_false hit,List.append_assoc,List.cons_append,List.nil_append]

end Ssc.UnrankCursor


