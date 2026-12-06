-- Prove2me | solution 1 for ssc_d1_frobenius_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:35.134203+00:00
-- url     : https://prove2.me/submissions/86373c71-77d9-4a3f-9923-6dedb5721f1c

import Definitions.hex_78.hex_b6.Def_SscInverseSeed
import Definitions.hex_71.hex_ca.Def_SscExtension
import Theorems.hex_c6.hex_92.Thm_ssc_d1_array_basis
import Mathlib.FieldTheory.Finite.Basic

namespace Ssc.D1.FrobeniusSeed

noncomputable def reductionMap (p : ℕ) (f : Polynomial (Scalars p)) :=
  AdjoinRoot.map (reduction p) f (f.map (reduction p)) (dvd_refl _)

private theorem coeffEven (p : ℕ) (z : Scalars p) (zero : reduction p z=0) : (2:Scalars p)∣z := by
  have rz : (z.val:ZMod 2)=0 := by rw [←map_natCast (reduction p) z.val,ZMod.natCast_zmod_val,zero]
  obtain ⟨k,h⟩ := (ZMod.natCast_eq_zero_iff z.val 2).mp rz
  refine ⟨(k:Scalars p),?_⟩
  calc z=(z.val:Scalars p) := (ZMod.natCast_zmod_val z).symm
       _=2*(k:Scalars p) := by rw [h]; push_cast; rfl

private theorem ofFnGet {A n} (f : Fin n→A) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_; simp
private theorem replicateGet {A n} (x : A) (i : Fin n) : (Vector.replicate n x).get i=x := by
  change (Vector.replicate n x)[i.val]=_; simp

theorem evenKernel (p : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic) (a : AdjoinRoot f)
    (zero : reductionMap p f a=0) : (2:AdjoinRoot f)∣a := by
  classical
  letI : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
  let e := f.natDegree
  let g := f.map (reduction p)
  let read := RingCode.evaluate (n:=e) (AdjoinRoot.of f) (AdjoinRoot.root f)
  let reduced := RingCode.evaluate (n:=e) (AdjoinRoot.of g) (AdjoinRoot.root g)
  obtain ⟨v,hv⟩ := (ssc_d1_array_basis f mon e rfl).1.surjective a
  change read v=a at hv
  let bits := Vector.ofFn (fun i=>reduction p (v.get i))
  have projected : reductionMap p f (read v)=reduced bits := by
    simp [reductionMap,read,reduced,RingCode.evaluate,bits,ofFnGet,g]
  have small (i : Fin e) : reduction p (v.get i)=0 := by
    have z : reduced (Vector.replicate e 0)=0 := by simp [reduced,RingCode.evaluate,replicateGet]
    have eq : bits=Vector.replicate e 0 :=
      (ssc_d1_array_basis g (mon.map _) e (mon.natDegree_map _)).1.injective
        (projected.symm.trans ((congrArg (reductionMap p f) hv).trans (zero.trans z.symm)))
    simpa only [bits,ofFnGet,replicateGet] using congrArg (fun a : Vector (ZMod 2) e=>a.get i) eq
  choose h div using fun i=>coeffEven p (v.get i) (small i)
  refine ⟨read (Vector.ofFn h),?_⟩
  rw [←hv]
  simp only [read,RingCode.evaluate,Finset.mul_sum,ofFnGet]
  apply Finset.sum_congr rfl
  intro i _
  rw [div i,map_mul,map_ofNat,mul_assoc]

/-- Raising a unit to the finite residue-field exponent supplies an inverse modulo two. -/
theorem seedEven (p d : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic) (degree : f.natDegree=d+1)
    (irr : Irreducible (f.map (reduction p))) (x : AdjoinRoot f) (unit : IsUnit x) :
    (2:AdjoinRoot f)∣1-x*x^(2^(d+1)-2) := by
  classical
  letI : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
  let g := f.map (reduction p)
  letI : Fact (Irreducible g) := ⟨irr⟩
  let equiv := (AdjoinRoot.powerBasisAux' (mon.map (reduction p))).repr.toEquiv.trans Finsupp.equivFunOnFinite
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ equiv.symm
  have size : Fintype.card (AdjoinRoot g)=2^(d+1) := (Fintype.card_congr equiv).trans (by
    simp [ZMod.card,mon.natDegree_map,degree])
  have h := FiniteField.pow_card_sub_one_eq_one (reductionMap p f x) (unit.map (reductionMap p f)).ne_zero
  change (reductionMap p f x)^((Fintype.card (AdjoinRoot g))-1)=1 at h
  rw [size] at h
  apply evenKernel p f mon
  have big : 1<2^(d+1) := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  rw [map_sub,map_one,map_mul,map_pow,←pow_succ',show 2^(d+1)-2+1=2^(d+1)-1 by omega,h,sub_self]

theorem seedValue {A R} [CommRing R] (ops : RingCode A) (read : A→R) (correct : ops.Correct read)
    (one x : A) (unit : read one=1) (d : ℕ) : read (seed ops one x d)=(read x)^(2^(d+1)-2) := by
  have value (n : ℕ) : read (accumulate ops x n one)=(read x)^(2^n-1) := by
    induction n with
    | zero => simpa [accumulate,unit]
    | succ n ih =>
      change read (ops.mul (ops.mul (accumulate ops x n one) (accumulate ops x n one)) x)=_
      rw [correct.2.2.2,correct.2.2.2,ih,←pow_add,←pow_succ,pow_succ (2:ℕ) n]
      congr 1
      have := Nat.two_pow_pos n; omega
  rw [seed,correct.2.2.2,value,←pow_add,pow_succ (2:ℕ) d]
  congr 1
  have := Nat.two_pow_pos d; omega

end Ssc.D1.FrobeniusSeed

open Ssc Ssc.D1

theorem solution {A : Type} (p d : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic)
    (degree : f.natDegree=d+1) (irr : Irreducible (f.map (reduction p))) (ops : RingCode A)
    (read : A→AdjoinRoot f) (arithmetic : ops.Correct read) (one x : A) (oneValue : read one=1) (unit : IsUnit (read x)) :
    read x*read (RingCode.refineInverse ops one x (p+1) (FrobeniusSeed.seed ops one x d))=1 := by
  let y := FrobeniusSeed.seed ops one x d
  have initial : (2:AdjoinRoot f)∣1-read x*read y := by
    rw [show read y=_ from FrobeniusSeed.seedValue ops read arithmetic one x oneValue d]
    exact FrobeniusSeed.seedEven p d f mon degree irr _ unit
  have newton (n : ℕ) : 1-read x*read (RingCode.refineInverse ops one x n y)=(1-read x*read y)^(2^n) := by
    induction n with
    | zero => simp [RingCode.refineInverse]
    | succ n ih =>
      let z := RingCode.refineInverse ops one x n y
      change 1-read x*read (ops.mul z (ops.sub (ops.add one one) (ops.mul x z)))=_
      rw [arithmetic.2.2.2,arithmetic.2.2.1,arithmetic.2.1,arithmetic.2.2.2,oneValue,pow_succ (2:ℕ) n,pow_mul]
      calc _ = (1-read x*read z)^2 := by ring
           _ = _ := congrArg (fun t:AdjoinRoot f=>t^2) ih
  obtain ⟨z,hz⟩ := initial
  have modZero : (2:Scalars p)^(p+1)=0 := by exact_mod_cast (ZMod.natCast_self (2^(p+1)))
  have ringZero : (2:AdjoinRoot f)^(p+1)=0 := by
    simpa only [map_pow,map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) modZero
  have result := newton (p+1)
  rw [hz,mul_pow,pow_eq_zero_of_le (Nat.lt_two_pow_self (n:=p+1)).le ringZero,zero_mul] at result
  exact (sub_eq_zero.mp result).symm
