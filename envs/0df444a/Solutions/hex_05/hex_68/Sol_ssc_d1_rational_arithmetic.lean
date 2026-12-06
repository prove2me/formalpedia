-- Prove2me | solution 1 for ssc_d1_rational_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:53.396276+00:00
-- url     : https://prove2.me/submissions/78416240-1cd9-4eb5-a534-d05fd3d45bfc

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery
namespace RationalArithmeticProof
open Ssc.D1

private theorem add (x y : List ℚ) :
    RingCode.readPolynomial id (RationalJet.add x y)=RingCode.readPolynomial id x+RingCode.readPolynomial id y := by
  induction x generalizing y with
  | nil => simp [RationalJet.add,RingCode.addCoefficients,RingCode.readPolynomial]
  | cons a as ih =>
    cases y with
    | nil => simp [RationalJet.add,RingCode.addCoefficients,RingCode.readPolynomial]
    | cons b bs =>
      change RingCode.readPolynomial id ((a+b)::RationalJet.add as bs)=_
      simp only [RingCode.readPolynomial,id_eq,ih,map_add]
      ring

private theorem scale (t : ℚ) (xs : List ℚ) :
    RingCode.readPolynomial id (xs.map (t*·))=Polynomial.C t*RingCode.readPolynomial id xs := by
  induction xs with
  | nil => simp [RingCode.readPolynomial]
  | cons x xs ih => simp only [List.map_cons,RingCode.readPolynomial,id_eq,ih,map_mul]; ring

private theorem neg (xs : List ℚ) : RingCode.readPolynomial id (xs.map Neg.neg) = -RingCode.readPolynomial id xs := by
  induction xs with
  | nil => simp [RingCode.readPolynomial]
  | cons x xs ih => simp only [List.map_cons,RingCode.readPolynomial,id_eq,ih,map_neg]; ring

private theorem multiply (x y : List ℚ) :
    RingCode.readPolynomial id (RationalJet.mul x y)=RingCode.readPolynomial id x*RingCode.readPolynomial id y := by
  induction x with
  | nil => simp [RationalJet.mul,RingCode.readPolynomial]
  | cons a as ih =>
    rw [RationalJet.mul,add,scale]
    simp only [RingCode.readPolynomial,id_eq,map_zero,zero_add,ih]
    ring

end RationalArithmeticProof

theorem solution :
    let read := Ssc.D1.RingCode.readPolynomial (id : ℚ → ℚ)
    Ssc.D1.RationalJet.ops.Correct read ∧
    (∀ (E : List ℚ) (n : ℕ), read (Ssc.D1.RationalJet.ops.power [1] E n)=(read E)^n) ∧
    (∀ (E : List ℚ) (n : ℕ), read (Ssc.D1.RationalJet.inverse E n)=Ssc.D1.inverseJet n (read E)) ∧
    ∀ (xs : List ℚ) (j : ℕ), (read xs).coeff j=xs[j]?.getD 0 := by
  let read := Ssc.D1.RingCode.readPolynomial (id : ℚ → ℚ)
  let ops := Ssc.D1.RationalJet.ops
  have correct : ops.Correct read := ⟨rfl,RationalArithmeticProof.add,fun x y => by
    change read (Ssc.D1.RationalJet.add x (y.map Neg.neg))=_
    dsimp only [read]
    rw [RationalArithmeticProof.add,RationalArithmeticProof.neg,sub_eq_add_neg],RationalArithmeticProof.multiply⟩
  have unit : read [1]=1 := by simp [read,Ssc.D1.RingCode.readPolynomial]
  refine ⟨correct,?_,?_,?_⟩
  · intro E n
    induction n with
    | zero => simpa [Ssc.D1.RingCode.power] using unit
    | succ n ih =>
      change read (ops.power [1] E n)=(read E)^n at ih
      change read (ops.mul (ops.power [1] E n) E)=_
      rw [correct.2.2.2,ih,pow_succ]
  · intro E n
    induction n with
    | zero => simp [Ssc.D1.RationalJet.inverse,Ssc.D1.inverseJet,Ssc.D1.RingCode.readPolynomial]
    | succ n ih =>
      change read (Ssc.D1.RationalJet.inverse E n)=Ssc.D1.inverseJet n (read E) at ih
      change read (ops.add [1] (ops.mul (ops.sub [1] E) (Ssc.D1.RationalJet.inverse E n)))=_
      rw [correct.2.1,correct.2.2.2,correct.2.2.1,unit,ih]
      unfold Ssc.D1.inverseJet
      rw [Finset.sum_range_succ',Finset.mul_sum]
      simp only [pow_succ',pow_zero,add_comm]
      rfl
  · intro xs j
    induction xs generalizing j with
    | nil => simp [Ssc.D1.RingCode.readPolynomial]
    | cons x xs ih =>
      cases j <;> simp [Ssc.D1.RingCode.readPolynomial,Polynomial.coeff_X_mul,ih]
