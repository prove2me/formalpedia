-- Prove2me | Definitions.hex_81.hex_ad.Def_SscBinaryPolynomials
-- name    : SscBinaryPolynomials
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:34.460652+00:00
-- url     : https://prove2.me/theorems/81ad79ae-7580-5388-8c73-923af2adb17f
-- title:
--   Binary coefficient words
-- statement:
--   Interpret a little-endian word as a polynomial over the two-element field and prove correctness of carryless addition and multiplication.

import Definitions.hex_eb.hex_52.Def_SscModulusSearch

namespace Ssc.D1.BinaryPolynomial

/-- Little-endian coefficients of a polynomial over the two-element field. -/
noncomputable def polynomial : List Bool→Polynomial (ZMod 2)
  | [] => 0
  | b::bs => Polynomial.C (if b then 1 else 0)+Polynomial.X*polynomial bs

def add : List Bool→List Bool→List Bool
  | [],y => y
  | b::xs,y => (b ^^ y.headD false)::add xs y.tail

def step (y : List Bool) (b : Bool) (acc : List Bool) :=
  if b then add y (false::acc) else false::acc

def product (x y : List Bool) := x.foldr (step y) []

def testProduct (x y w : List Bool) :=
  !((add (product (x++[true]) (y++[true])) (w++[true])).any id)

@[simp] theorem addNil (x : List Bool) : add x []=x := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp [add,ih]

theorem length (x y : List Bool) : (add x y).length=max x.length y.length := by
  induction x generalizing y with
  | nil => simp [add]
  | cons b xs ih =>
    cases y with
    | nil => simp
    | cons c ys => simp [add,ih,Nat.succ_max_succ]

theorem digitSum (a b : Bool) :
    (if a ^^ b then 1 else 0 : ZMod 2)=(if a then 1 else 0)+(if b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem interpretAdd (x y : List Bool) : polynomial (add x y)=polynomial x+polynomial y := by
  induction x generalizing y with
  | nil => simp [add,polynomial]
  | cons b xs ih =>
    cases y with
    | nil => simp [polynomial]
    | cons c ys =>
      simp only [add,List.headD_cons,List.tail_cons,polynomial,ih,digitSum,map_add]
      ring

theorem interpretProduct (x y : List Bool) : polynomial (product x y)=polynomial x*polynomial y := by
  induction x with
  | nil => simp [product,polynomial]
  | cons b xs ih =>
    change polynomial (step y b (product xs y))=_
    cases b <;> simp [step,interpretAdd,polynomial,ih] <;> ring

theorem coeff (x : List Bool) (i : ℕ) :
    (polynomial x).coeff i=(if x[i]?.getD false then 1 else 0) := by
  induction x generalizing i with
  | nil => simp [polynomial]
  | cons b xs ih => cases i with
    | zero => cases b <;> simp [polynomial]
    | succ i => cases b <;> simp [polynomial,Polynomial.coeff_X_mul,Polynomial.coeff_one,ih]

theorem zeroIff (w : List Bool) : w.any id=false ↔ polynomial w=0 := by
  induction w with
  | nil => simp [polynomial]
  | cons b bs ih =>
    cases b with
    | false => simp [polynomial,ih,Polynomial.X_ne_zero]
    | true =>
      simp only [List.any_cons,id_eq,Bool.true_or,Bool.true_eq_false]
      constructor
      · exact False.elim
      intro h
      have h0 := congrArg (fun p : Polynomial (ZMod 2)=>p.coeff 0) h
      simp [polynomial] at h0

theorem completeDigit {n : ℕ} (w : Fin n→Bool) (i : ℕ) :
    (if (List.ofFn w++[true])[i]?.getD false then 1 else 0 : ZMod 2)=monicDigit w i := by
  by_cases h : i<n
  · simp [List.getElem?_append_left (by simpa using h : i<(List.ofFn w).length),List.getElem?_eq_getElem (by simpa using h : i<(List.ofFn w).length),monicDigit,h]
  · have hi : (List.ofFn w).length ≤ i := by simpa using Nat.le_of_not_gt h
    rw [List.getElem?_append_right hi,List.length_ofFn]
    by_cases eq : i=n
    · simp [eq,monicDigit]
    · have pos : 0 < i-n := by omega
      have high : [true][i-n]?=none := List.getElem?_eq_none (by change 1 ≤ i-n; omega)
      simp [high,monicDigit,h,eq]

end Ssc.D1.BinaryPolynomial


