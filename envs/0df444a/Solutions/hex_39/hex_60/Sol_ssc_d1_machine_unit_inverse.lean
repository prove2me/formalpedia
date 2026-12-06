-- Prove2me | solution 1 for ssc_d1_machine_unit_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:06.018804+00:00
-- url     : https://prove2.me/submissions/cdc63dc4-584a-4d05-a500-7e327c852cb8

import Definitions.hex_9e.hex_d4.Def_SscCoefficientMachine
import Definitions.hex_64.hex_49.Def_SscInverseProgram
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_1a.hex_09.Thm_ssc_d1_frobenius_inverse
import Theorems.hex_c6.hex_92.Thm_ssc_d1_array_basis
import Theorems.hex_ba.hex_ef.Thm_ssc_d1_array_quotient
import Theorems.hex_2b.hex_cb.Thm_ssc_d1_array_unit

open Ssc Ssc.D1 Ssc.D1.WordRing

private theorem relation {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (f : Polynomial R) (mon : f.Monic)
    (degree : f.natDegree=d+1) (low : Vector R (d+1)) (coeff : ∀ i : Fin (d+1),low.get i=f.coeff i.val) :
    (AdjoinRoot.root f)^(d+1) = -RingCode.evaluate (AdjoinRoot.of f) (AdjoinRoot.root f) low := by
  have h := AdjoinRoot.eval₂_root f
  rw [Polynomial.eval₂_eq_sum_range,degree,Finset.sum_range_succ] at h
  have top : f.coeff (d+1)=1 := degree ▸ mon.coeff_natDegree
  rw [top,map_one,one_mul] at h
  unfold RingCode.evaluate
  simp_rw [coeff]
  rw [Fin.sum_univ_eq_sum_range (fun i=>AdjoinRoot.of f (f.coeff i)*(AdjoinRoot.root f)^i) (d+1)]
  exact eq_neg_of_add_eq_zero_right h

attribute [local irreducible] InverseProgram.inverse

theorem solution (p d : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic)
    (degree : f.natDegree=d+1) (irr : Irreducible (f.map (reduction p)))
    (low x : Vector (Scalars p) (d+1)) (coeff : ∀ i : Fin (d+1),low.get i=f.coeff i.val)
    (unit : IsUnit (RingCode.evaluate (AdjoinRoot.of f) (AdjoinRoot.root f) x)) :
    let K := CoefficientMachine.quotient WordRing.residues
    let params := CoefficientMachine.base (p+1) d low
    let enc := Pointwise.words (TapeCodec.residue (p+1)).write
    let one := RingCode.scalarOne (p:=p+1) (d:=d)
    ∃ y, RingCode.inverse low x=some y ∧ ∀ s : WordCode.Store (75+32),
      Agrees K.settings (s ∘ CoefficientProgram.internal 75) params →
      s (WordPlan.publicPort 75 0)=enc one → s (WordPlan.publicPort 75 1)=enc x →
      (s (WordPlan.publicPort 75 6)).length=p+1 → (s (WordPlan.publicPort 75 7)).length=d →
      (InverseProgram.inverse K).proc.result s (WordPlan.publicPort 75 2)=enc y := by
  classical
  letI : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
  let K := CoefficientMachine.quotient WordRing.residues
  let base := RingCode.residues (p+1)
  let ops := base.quotient low
  let enc := (TapeCodec.residue (p+1)).write
  let bytes := Pointwise.words (n:=d+1) enc
  let one := RingCode.scalarOne (p:=p+1) (d:=d)
  let read := RingCode.evaluate (n:=d+1) (AdjoinRoot.of f) (AdjoinRoot.root f)
  let params := CoefficientMachine.base (p+1) d low
  have ok : Implements K params ops bytes := CoefficientMachine.correct _ _ base enc (ssc_d1_residue_arithmetic _ _)
    (fun a=>by simp [enc,TapeCodec.residue]) (by simp [base,RingCode.residues,enc,TapeCodec.residue,List.map_const]) low
  have math : ops.Correct read := ssc_d1_array_quotient base (AdjoinRoot.of f)
    ⟨map_zero _,map_add _,map_sub _,map_mul _⟩ low _ (relation f mon degree low coeff)
  have oneVal : read one=1 := by
    have coordinate (i : Fin (d+1)) : one.get i=(if i=0 then 1 else 0) := by
      change (Vector.ofFn (fun j : Fin (d+1)=>if j=0 then (1:Scalars p) else 0))[i.val]=_
      simp
    unfold read RingCode.evaluate
    rw [Finset.sum_eq_single (0:Fin (d+1))]
    · simp [coordinate]
    · intro j _ ne; simp [coordinate,ne]
    · simp
  let z := RingCode.refineInverse ops one x (p+1) (FrobeniusSeed.seed ops one x d)
  have zUnit : read x*read z=1 := ssc_d1_frobenius_inverse p d f mon degree irr ops read math one x oneVal unit
  obtain ⟨_,exists_,unique_⟩ := ssc_d1_array_unit (Nat.succ_pos p) f mon degree low x coeff
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (exists_.mpr unit)
  have inv : read x*read y=1 := unique_ y hy
  have same : z=y := (ssc_d1_array_basis f mon (d+1) degree).1.injective (show read z=read y from calc
    read z=(read x*read y)*read z := by rw [inv,one_mul]
    _=(read x*read z)*read y := by ring
    _=_ := by rw [zUnit,one_mul])
  refine ⟨y,hy,?_⟩
  intro s args lhs rhs prec ext
  have r := InverseProgram.run K params ops bytes ok one x s args lhs rhs
  rw [prec,ext] at r
  change (InverseProgram.inverse K).proc.result s (WordPlan.publicPort 75 2)=bytes y
  change (InverseProgram.inverse K).proc.result s (WordPlan.publicPort 75 2)=bytes z at r
  exact r.trans (congrArg bytes same)
