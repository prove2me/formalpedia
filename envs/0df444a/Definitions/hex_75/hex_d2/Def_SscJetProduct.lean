-- Prove2me | Definitions.hex_75.hex_d2.Def_SscJetProduct
-- name    : SscJetProduct
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:07.473597+00:00
-- url     : https://prove2.me/theorems/75d227fe-0952-58f1-bc29-00463f0444f7
-- title:
--   Polynomial multiplication of rational coefficient lists
-- statement:
--   The one-tape program forms a convolution by successive scaled rows and proves a polynomial size bound on intermediate arrays.

import Definitions.hex_5a.hex_86.Def_SscJetBounds

namespace Ssc.D1.JetProduct

open WordCode WordFunction WordRecords JetTape JetBounds

def Sound := ∀(x y : List ℚ) (D E : ℕ), (RationalJet.common D x → RationalJet.common E y → RationalJet.common (D*E) (RationalJet.mul x y)) ∧
  RationalJet.mass (RationalJet.mul x y)≤RationalJet.mass x*RationalJet.mass y

theorem productBound (sound : Sound) {xs ys u v} (a : Envelope xs u) (b : Envelope ys v) :
    Envelope (RationalJet.mul xs ys) (u+v) := by
  obtain ⟨D,pos,first,num⟩ := a.bounded
  obtain ⟨E,gt,second,den⟩ := b.bounded
  have alg := sound xs ys D E
  refine ⟨⟨D*E,Nat.mul_pos pos gt,?_,alg.1 num den⟩,?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul first second
  · rw [pow_add]; exact alg.2.trans (mul_le_mul a.norm b.norm (nonnegative _) (by positivity))

theorem dropBound {xs u} (h : Envelope xs u) (i : ℕ) : Envelope (xs.drop i) u := by
  obtain ⟨D,pos,cap,ok⟩ := h.bounded
  refine ⟨⟨D,pos,cap,fun q hq=>ok q (List.mem_of_mem_drop hq)⟩,?_⟩
  suffices RationalJet.mass (xs.drop i)≤RationalJet.mass xs from this.trans h.norm
  clear h ok
  induction xs generalizing i with
  | nil => simp [RationalJet.mass]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (le_add_of_nonneg_left (abs_nonneg x))

theorem mulLength (xs ys : List ℚ) : (RationalJet.mul xs ys).length≤xs.length+ys.length := by
  induction xs with
  | nil => simp [RationalJet.mul]
  | cons x xs ih =>
    rw [RationalJet.mul,addLen,List.length_map,List.length_cons,List.length_cons]
    omega

def next (s : Store 4) :=
  let x := s 2
  let j := length x - 1 -(s 0).length
  scaledRow (JetTape.cell x j) (s 3) (s 1)

def bound (x y : List Bool) := room (length x+length y) (x.length+y.length)
def evaluate (x y : List Bool) := WordFold.run next (![x,y] : Store 2) (array []) (length x) (bound x y)

noncomputable def routine (alu : BinaryMagnitude.Sound) : Routine (fun s : Store 2=>evaluate (s 0) (s 1)) := by
  let left := argument (2:Fin 4)
  let last := GridConstruction.difference (CoefficientList.pred (size (firstWord left))) (size (argument (0:Fin 4)))
  let step : Routine next := scaled alu (readCell alu left last) (argument (3:Fin 4)) (argument (1:Fin 4))
  let x := argument (0:Fin 2)
  let y := argument (1:Fin 2)
  let m := plus (size (firstWord x)) (size (firstWord y))
  let b := plus (size x) (size y)
  let C := plus (times (plus (times (constant 14) (plus (times (constant 2) b) (constant 1))) (constant 9)) m) (constant 1)
  apply (WordFold.routine step (literal (array [])) (size (firstWord x)) C).convert
  intro s
  have fields : (![s 0,s 1]:Store 2)=s := by funext j; fin_cases j <;> rfl
  unfold evaluate
  rw [fields]; rfl

theorem preceding {α : Type} (xs : List α) (j : ℕ) (h : j<xs.length) :
    xs.drop j=xs[j]::xs.drop (j+1) := by
  exact (List.getElem_cons_drop h).symm

theorem correct (sound : Sound) (xs ys : List ℚ) : evaluate (array xs) (array ys)=array (RationalJet.mul xs ys) := by
  let x := array xs
  let y := array ys
  let v := xs.length
  let s : Store 2 := ![x,y]
  let f := fun i=>array (RationalJet.mul (xs.drop (v-i)) ys)
  have init : f 0=array [] := by simp [f,v,RationalJet.mul]
  have step (i : ℕ) (hi : i<v) : next (Fin.cons (natWord i) (Fin.cons (f i) s))=f (i+1) := by
    let j := v-1-i
    have eq : v-(i+1)=j := by dsimp [j]; omega
    have shift : v-i=j+1 := by dsimp [j]; omega
    have good : j<xs.length := by dsimp [j,v] at *; omega
    change scaledRow (JetTape.cell x (length x-1-(natWord i).length)) y (f i)=_
    rw [lengthNat,show length x=v from arrayLength xs,cellAt]
    have item : JetTape.get xs j=xs[j] := by simp [JetTape.get,good]
    rw [show JetTape.get xs (v-1-i)=xs[j] from item]
    change scaledRow xs[j] (array ys) (array (RationalJet.mul (xs.drop (v-i)) ys))=array (RationalJet.mul (xs.drop (v-(i+1))) ys)
    rw [eq,shift,preceding xs j good,RationalJet.mul,scaledCorrect]
  have fits (i : ℕ) (_ : i≤v) : (f i).length≤bound x y := by
    have c := productBound sound (dropBound (stored xs) (v-i)) (stored ys)
    have w := tableBound c
    have len := (mulLength (xs.drop (v-i)) ys).trans (Nat.add_le_add_right (show (xs.drop (v-i)).length≤xs.length by simp) _)
    apply w.trans
    change _≤room (length x+length y) (x.length+y.length)
    rw [show length x=xs.length from arrayLength xs, show length y=ys.length from arrayLength ys]
    unfold room
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _
  change WordFold.run next s (array []) (length x) (bound x y)=_
  rw [show length x=v from arrayLength xs,←init,WordFold.trace next s f v _ step fits]
  simp [f]

end Ssc.D1.JetProduct


