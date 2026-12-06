-- Prove2me | Definitions.hex_4c.hex_58.Def_SscSampleInterpolation
-- name    : SscSampleInterpolation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:27.702094+00:00
-- url     : https://prove2.me/theorems/4c586594-a7d0-55c1-a8d5-61463e18e111
-- title:
--   Binary sampling tables and uniqueness of coefficient lists
-- statement:
--   All binary sampling points occur exactly once. Equal-length coefficient lists with the same decoded polynomial are equal under an injective decoder.

import Definitions.hex_cb.hex_49.Def_SscInterpolationMachine
import Definitions.hex_9e.hex_d4.Def_SscCoefficientMachine
import Definitions.hex_15.hex_fe.Def_SscArrayTree

namespace Ssc.D1.InterpolationMachine

def sampleRows {d k p} (low : Vector (ZMod (2^p)) (d+1)) (values : (Fin (d+1)→Bool)→SampleBlock d k p) :=
  (RingCode.bitWords (d+1)).map (fun x=>(RingCode.pointBlock (k:=k) low x,values x))

theorem allPoints (n : ℕ) : (RingCode.bitWords n).Nodup ∧ (RingCode.bitWords n).length=2^n := by
  induction n with
  | zero => simp [RingCode.bitWords]
  | succ n ih =>
    have inject (b : Bool) : Function.Injective (fun w : Fin n→Bool=>Fin.cons (n:=n) (α:=fun _=>Bool) b w) := by
      intro x y eq; funext i; simpa using congrFun eq i.succ
    refine ⟨List.nodup_append.mpr ⟨ih.1.map (inject false),ih.1.map (inject true),?_⟩,
      by simp [RingCode.bitWords,ih.2,pow_succ,Nat.mul_two]⟩
    intro f hf g hg eq
    subst g
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hf
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hg
    have h := congrFun (ha.trans hb.symm) 0
    simp at h

theorem polyCoeff {B R} [CommRing R] (read : B→R) (xs : List B) (i : ℕ) :
    (RingCode.readPolynomial read xs).coeff i=((xs[i]?).map read).getD 0 := by
  induction xs generalizing i with
  | nil => simp [RingCode.readPolynomial]
  | cons a xs ih =>
    cases i with
    | zero => simp [RingCode.readPolynomial,Polynomial.coeff_X_mul_zero]
    | succ n => simp [RingCode.readPolynomial,Polynomial.coeff_X_mul,ih,Polynomial.coeff_C]

theorem uniqueList {B R} [CommRing R] (read : B→R) (injective : Function.Injective read) (xs ys : List B)
    (length : xs.length=ys.length) (same : RingCode.readPolynomial read xs=RingCode.readPolynomial read ys) : xs=ys := by
  apply List.ext_getElem length
  intro i hi hj
  apply injective
  have eq := congrArg (fun f : Polynomial R=>f.coeff i) same
  simpa [polyCoeff,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using eq

theorem quotientNontrivial {R : Type} [CommRing R] [Nontrivial R] (f : Polynomial R) (mon : f.Monic) (pos : 0<f.natDegree) :
    Nontrivial (AdjoinRoot f) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro h
  have one := mon.eq_one_of_isUnit (Ideal.span_singleton_eq_top.mp h)
  simp [one] at pos

end Ssc.D1.InterpolationMachine


