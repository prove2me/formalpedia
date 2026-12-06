-- Prove2me | Definitions.hex_a2.hex_17.Def_SscGridPolynomial
-- name    : SscGridPolynomial
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:01.833109+00:00
-- url     : https://prove2.me/theorems/a217261e-7145-5102-8f2c-124d57619585
-- title:
--   The list of grid factors
-- statement:
--   Verifies multiplication by a linear factor, traversal of the factors in the required order, and the growth of the coefficients at every intermediate stage.

import Definitions.hex_e7.hex_b9.Def_SscCoefficientList
import Mathlib.Data.Int.Lemmas

namespace Ssc.D1.CoefficientList

open WordCode WordCode.WordFunction WordCode.WordRecords

private theorem sumWidth (xs ys : List ℤ) :
    (RingCode.addCoefficients integerCode xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [RingCode.addCoefficients]
  | cons x xs ih => cases ys <;> simp [RingCode.addCoefficients,ih]

private theorem sumAt (xs ys : List ℤ) (j : ℕ) :
    get 0 (RingCode.addCoefficients integerCode xs ys) j=get 0 xs j+get 0 ys j := by
  induction xs generalizing ys j with
  | nil => simp [get,RingCode.addCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [get,RingCode.addCoefficients]
    | cons y ys => cases j with
      | zero => rfl
      | succ j => exact ih ys j

private theorem scaleAt (b : ℤ) (xs : List ℤ) (j : ℕ) : get 0 (xs.map (b*·)) j=b*get 0 xs j := by
  simp only [get,List.getElem?_map]; cases xs[j]? <;> simp

theorem linearWidth (b m : ℤ) (xs : List ℤ) : (multiplyLinear b m xs).length=xs.length+1 := by
  simp [multiplyLinear,sumWidth]

theorem linearAt (b m : ℤ) (xs : List ℤ) (j : ℕ) :
    get 0 (multiplyLinear b m xs) j=b*get 0 xs j+m*(if j=0 then 0 else get 0 xs (j-1)) := by
  rw [multiplyLinear,sumAt,scaleAt]
  cases j with
  | zero => simp [get]
  | succ j => simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]; change _+get 0 (xs.map (m*·)) j=_; rw [scaleAt]

def linearWord (b m : ℤ) (raw : List Bool) :=
  emit (width raw+1) (fun i=>BinaryInt.write (b*coefficient raw i+m*previous raw i))

theorem linearTable (b m : ℤ) (xs : List ℤ) : linearWord b m (table BinaryInt.write xs)=table BinaryInt.write (multiplyLinear b m xs) := by
  rw [linearWord,widthTable,←linearWidth b m xs]
  apply exactTable; intro j
  rw [coeffTable,previous,coeffTable]
  apply congrArg BinaryInt.write
  rw [←linearAt, get,List.getElem?_eq_getElem j.isLt]; rfl

def descending {α : Type} (N : ℕ) (f : ℕ→α→α) (x : α) : ℕ→α
  | 0 => x
  | k+1 => f (N-1-k) (descending N f x k)

theorem suffix {α : Type} (N : ℕ) (f : ℕ→α→α) (x : α) (j : ℕ) (bound : j≤N) :
    descending N f x j=((List.range N).drop (N-j)).foldr f x := by
  induction j with
  | zero => simp [descending,List.drop_of_length_le (show (List.range N).length≤N by simp)]
  | succ j ih =>
    have fits : N-(j+1)<(List.range N).length := by simp; omega
    rw [descending,ih (by omega),List.drop_eq_getElem_cons fits,List.foldr_cons,List.getElem_range]
    rw [show N-(j+1)+1=N-j by omega,show N-(j+1)=N-1-j by omega]

theorem composition {α} (N : ℕ) (f : ℕ→α→α) (x : α) :
    descending N f x N=(List.range N).foldr f x := by simpa using suffix N f x N le_rfl

def factor (N t r j : ℕ) (xs : List ℤ) := if j=r then xs else multiplyLinear ((t:ℤ)-j) N xs
def stages (N t r : ℕ) := descending N (factor N t r) [1]

theorem lookupBound (xs : List ℤ) (j b : ℕ) (bound : ∀v∈xs,Int.natAbs v≤b) : (get 0 xs j).natAbs≤b := by
  unfold get
  cases h : xs[j]? with
  | none => simp
  | some v => exact bound v (List.mem_of_getElem? h)

theorem stageBound (N t r k : ℕ) (small : k≤N) :
    (stages N t r k).length≤k+1 ∧ ∀v∈stages N t r k,Int.natAbs v≤(2*(N+t+1))^k := by
  induction k with
  | zero => simp [stages,descending]
  | succ k ih =>
    let xs := stages N t r k
    let j := N-1-k
    obtain ⟨len,coeff⟩ := ih (by omega)
    change (factor N t r j xs).length≤_ ∧ ∀v∈factor N t r j xs,_
    by_cases hit : j=r
    · rw [factor,if_pos hit]; refine ⟨by change (stages N t r k).length≤_; omega,?_⟩
      intro v hv; exact (coeff v hv).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ k))
    · rw [factor,if_neg hit,linearWidth]
      refine ⟨by change (stages N t r k).length+1≤_; omega,?_⟩
      intro v hv
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hv
      have vv : get 0 (multiplyLinear ((t:ℤ)-j) N xs) i=v := by rw [get,List.getElem?_eq_getElem hi]; exact e
      rw [←vv,linearAt]
      have boundA := lookupBound xs i _ coeff
      have boundB : (if i=0 then (0:ℤ) else get 0 xs (i-1)).natAbs≤(2*(N+t+1))^k := by
        split <;> first | simp | exact lookupBound xs _ _ coeff
      have h₁ : ((t:ℤ)-j).natAbs≤N+t+1 := Int.natAbs_coe_sub_coe_le_of_le (by omega) (by dsimp [j]; omega)
      have h₂ : (N:ℤ).natAbs≤N+t+1 := by simp; omega
      refine (Int.natAbs_add_le ..).trans ?_
      simp only [Int.natAbs_mul]
      have b₁ := Nat.mul_le_mul h₁ boundA
      have b₂ := Nat.mul_le_mul h₂ boundB
      rw [pow_succ]; nlinarith

end Ssc.D1.CoefficientList


