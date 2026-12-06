-- Prove2me | solution 1 for ssc_d1_array_unit
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:33.086101+00:00
-- url     : https://prove2.me/submissions/b68f2300-e71d-4a01-afe8-de34f69a8d1e

import Definitions.hex_5b.hex_6e.Def_SscRingInverse
import Theorems.hex_c6.hex_92.Thm_ssc_d1_array_basis
import Theorems.hex_ba.hex_ef.Thm_ssc_d1_array_quotient
namespace UnitSearchProof
open Ssc.D1.RingCode

private theorem allWords (n : ℕ) : (bitWords n).length=2^n ∧ ∀ w, w∈bitWords n := by
  induction n with
  | zero =>
    refine ⟨rfl,fun w => ?_⟩
    have eq : w=Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [bitWords,eq]
  | succ n ih =>
    refine ⟨by simp [bitWords,ih.1,pow_succ,Nat.mul_two],fun w => ?_⟩
    have mem := ih.2 (Fin.tail w)
    have rep := Fin.cons_self_tail w
    cases h : w 0
    · apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨Fin.tail w,mem,h ▸ rep⟩
    · apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨Fin.tail w,mem,h ▸ rep⟩

private theorem newton {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R)
    (correct : ops.Correct read) (one x y : X) (oneVal : read one=1) (s : ℕ) :
    1-read x*read (refineInverse ops one x s y)=(1-read x*read y)^(2^s) := by
  induction s with
  | zero => simp [refineInverse]
  | succ s ih =>
    let b := refineInverse ops one x s y
    change 1-read x*read (ops.mul b (ops.sub (ops.add one one) (ops.mul x b)))=_
    rw [correct.2.2.2,correct.2.2.1,correct.2.1,correct.2.2.2,oneVal,pow_succ (2:ℕ),pow_mul]
    calc
      _ = (1-read x*read b)^2 := by ring
      _ = _ := congrArg (fun a : R => a^2) ih

@[simp] private theorem vecGet {X : Type} {n : ℕ} (v : Fin n → X) (i : Fin n) : (Vector.ofFn v).get i=v i := by
  change (Vector.ofFn v)[i.val]=_
  simp

private theorem rootRelation {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (f : Polynomial R)
    (mon : f.Monic) (deg : f.natDegree=d+1) (low : Vector R (d+1)) (coeff : ∀ i, low.get i=f.coeff i.val) :
    (AdjoinRoot.root f)^(d+1) = -evaluate (AdjoinRoot.of f) (AdjoinRoot.root f) low := by
  have root := AdjoinRoot.eval₂_root f
  rw [Polynomial.eval₂_eq_sum_range,deg,Finset.sum_range_succ] at root
  have lead : f.coeff (d+1)=1 := deg ▸ mon.coeff_natDegree
  rw [lead,map_one,one_mul] at root
  unfold evaluate
  simp_rw [coeff]
  rw [Fin.sum_univ_eq_sum_range (fun i => AdjoinRoot.of f (f.coeff i)*(AdjoinRoot.root f)^i) (d+1)]
  exact eq_neg_of_add_eq_zero_right root

private theorem parity {p n : ℕ} (v : Vector (ZMod (2^p)) n) :
    ∃ (w : Fin n → Bool) (h : Vector (ZMod (2^p)) n),
      ∀ i, v.get i=(bitVector w).get i+2*h.get i := by
  let w := fun i => decide ((v.get i).val%2=1)
  let h := Vector.ofFn (fun i => (((v.get i).val/2:ℕ) : ZMod (2^p)))
  refine ⟨w,h,fun i => ?_⟩
  let a := (v.get i).val
  have low : a=(if a%2=1 then 1 else 0)+2*(a/2) := by
    have hk := Nat.mod_add_div a 2
    split <;> omega
  calc
    v.get i = (a:ZMod (2^p)) := (ZMod.natCast_zmod_val _).symm
    _ = _ := by
      have lifted := congrArg (fun z : ℕ => (z:ZMod (2^p))) low
      by_cases e : a%2=1 <;> simpa [w,h,bitVector,←show (v.get i).val=a by rfl,e] using lifted

end UnitSearchProof

theorem solution {p d : ℕ} (hp : 0<p) (f : Polynomial (ZMod (2^p))) (mon : f.Monic) (degree : f.natDegree=d+1)
    (low x : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=f.coeff i.val) :
    let read := Ssc.D1.RingCode.evaluate (n:=d+1) (AdjoinRoot.of f) (AdjoinRoot.root f)
    let result := Ssc.D1.RingCode.inverse low x
    (Ssc.D1.RingCode.bitWords (d+1)).length=2^(d+1) ∧
    (result.isSome=true ↔ IsUnit (read x)) ∧ ∀ y, result=some y → read x*read y=1 := by
  classical
  let _ : Fact (1<2^p) := ⟨Nat.one_lt_pow hp.ne' (by decide)⟩
  let read := Ssc.D1.RingCode.evaluate (n:=d+1) (AdjoinRoot.of f) (AdjoinRoot.root f)
  let ops := (Ssc.D1.RingCode.residues p).quotient low
  let one := Ssc.D1.RingCode.scalarOne (d:=d) (p:=p)
  have ok : ops.Correct read := ssc_d1_array_quotient (Ssc.D1.RingCode.residues p) (AdjoinRoot.of f)
    ⟨map_zero _,map_add _,map_sub _,map_mul _⟩ low _ (UnitSearchProof.rootRelation f mon degree low coeff)
  have oneVal : read one=1 := by
    unfold read Ssc.D1.RingCode.evaluate
    rw [Finset.sum_eq_single (0:Fin (d+1))]
    · simp [one,Ssc.D1.RingCode.scalarOne]
    · intro j _ ne
      simp [one,Ssc.D1.RingCode.scalarOne,ne]
    · simp
  let guesses := (Ssc.D1.RingCode.bitWords (d+1)).map (fun w =>
    Ssc.D1.RingCode.refineInverse ops one x p (Ssc.D1.RingCode.bitVector w))
  let result := guesses.find? (fun y => decide (ops.mul x y=one))
  have sound (y) (hit : result=some y) : read x*read y=1 := by
    have eq : ops.mul x y=one := of_decide_eq_true (List.find?_some (p:=fun z => decide (ops.mul x z=one)) hit)
    exact (ok.2.2.2 _ _).symm.trans ((congrArg read eq).trans oneVal)
  refine ⟨(UnitSearchProof.allWords _).1,⟨?_,?_⟩,sound⟩
  · change result.isSome=true → _
    cases h : result with
    | none => simp
    | some y => exact fun _ => isUnit_iff_exists_inv.mpr ⟨read y,sound y h⟩
  · intro unit
    obtain ⟨a,ha⟩ := unit.exists_right_inv
    have basis := (ssc_d1_array_basis f mon _ degree).1
    obtain ⟨v,hv⟩ := basis.surjective a
    obtain ⟨w,h,digits⟩ := UnitSearchProof.parity v
    let b := Ssc.D1.RingCode.bitVector (p:=p) w
    have rep : read v=read b+2*read h := by
      unfold read Ssc.D1.RingCode.evaluate
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [digits,map_add,map_mul,map_ofNat]
      ring
    have hv' : read v=a := hv
    have prod : read x*read v=1 := by rw [hv']; exact ha
    have err : 1-read x*read b=2*(read x*read h) := by
      calc
        _ = read x*(read v-read b) := by rw [mul_sub,prod]
        _ = _ := by rw [rep]; ring
    let y := Ssc.D1.RingCode.refineInverse ops one x p b
    have refinement := UnitSearchProof.newton ops read ok one x b oneVal p
    have scalarZero : (2:ZMod (2^p))^p=0 := by exact_mod_cast ZMod.natCast_self (2^p)
    have zero : (2:AdjoinRoot f)^p=0 := by simpa only [map_pow,map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) scalarZero
    have correct : read x*read y=1 := by
      rw [err,mul_pow,pow_eq_zero_of_le (Nat.lt_two_pow_self (n:=p)).le zero,zero_mul] at refinement
      exact (sub_eq_zero.mp refinement).symm
    have matchOne : ops.mul x y=one := basis.injective ((ok.2.2.2 x y).trans (correct.trans oneVal.symm))
    change result.isSome=true
    apply List.find?_isSome.mpr
    exact ⟨y,List.mem_map.mpr ⟨w,(UnitSearchProof.allWords _).2 w,rfl⟩,decide_eq_true matchOne⟩
