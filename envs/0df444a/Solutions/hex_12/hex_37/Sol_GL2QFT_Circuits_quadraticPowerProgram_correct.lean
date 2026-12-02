-- Prove2me | solution 1 for GL2QFT.Circuits.quadraticPowerProgram_correct
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T12:57:01.104592+00:00
-- url     : https://prove2.me/submissions/c46f2f2f-6c76-4715-89a4-a497c7ae27a1

import Definitions.hex_00.hex_0f.Def_GL2QFT_Circuits_QuadraticPowerProgram

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.QuadraticPowerProgram
namespace QuadraticPowerMathRL

lemma coeff_eval (D : FieldData) (a b : D.Fq) :
    coords D (eval D (a,b))=(a,b) := by
  have hp : (Polynomial.C a+Polynomial.C b*Polynomial.X).natDegree≤1 := by
    apply le_trans (Polynomial.natDegree_add_le _ _) (max_le _ _)
    · simp
    · apply le_trans Polynomial.natDegree_mul_le
      simp
  have hdeg : (Polynomial.C a+Polynomial.C b*Polynomial.X).degree < D.F.degree := by
    apply Polynomial.degree_lt_degree
    rw [D.F_deg]; omega
  have hm : eval D (a,b)=AdjoinRoot.mk D.F (Polynomial.C a+Polynomial.C b*Polynomial.X) := by
    simp [eval,map_add,map_mul]
  simp only [coords,hm,AdjoinRoot.modByMonicHom_mk]
  rw [(Polynomial.modByMonic_eq_self_iff D.F_monic).mpr hdeg]
  simp

lemma coords_eval (D : FieldData) (x : Pair D) : coords D (eval D x)=x := by
  rcases x with ⟨a,b⟩
  exact coeff_eval D a b

lemma coords_injective (D : FieldData) : Function.Injective (coords D) := by
  intro z w h
  apply (AdjoinRoot.powerBasisAux' D.F_monic).repr.injective
  ext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have hi : i.val < 2 := D.F_deg ▸ i.isLt
  have h0 := congrArg (fun p : Pair D=>p.1) h
  have h1 := congrArg (fun p : Pair D=>p.2) h
  rcases (show i.val=0 ∨ i.val=1 by omega) with he|he
  · simpa only [coords,he] using h0
  · simpa only [coords,he] using h1

lemma eval_coords (D : FieldData) (z : D.Fq2) : eval D (coords D z)=z :=
  coords_injective D (coords_eval D (coords D z))

lemma eval_injective (D : FieldData) : Function.Injective (eval D) := by
  intro x y h
  have hc := congrArg (coords D) h
  simpa only [coords_eval] using hc

lemma root_relation (D : FieldData) :
    AdjoinRoot.root D.F^2+algebraMap D.Fq D.Fq2 (D.F.coeff 1)*AdjoinRoot.root D.F+
      algebraMap D.Fq D.Fq2 (D.F.coeff 0)=0 := by
  have h2 : D.F.coeff 2=1 := D.F_deg ▸ D.F_monic.coeff_natDegree
  have hf := Polynomial.as_sum_range' D.F 3 (by rw [D.F_deg]; decide)
  have hf' : D.F=Polynomial.C (D.F.coeff 0)+Polynomial.C (D.F.coeff 1)*Polynomial.X+Polynomial.X^2 := by
    simpa [Finset.sum_range_succ,h2,←Polynomial.C_mul_X_pow_eq_monomial] using hf
  have hr := congrArg (AdjoinRoot.mk D.F) hf'
  simp only [AdjoinRoot.mk_self,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at hr
  change 0=algebraMap D.Fq D.Fq2 (D.F.coeff 0)+algebraMap D.Fq D.Fq2 (D.F.coeff 1)*AdjoinRoot.root D.F+
    AdjoinRoot.root D.F^2 at hr
  linear_combination -hr

lemma eval_one (D : FieldData) : eval D (one D)=1 := by simp [one,eval]

lemma eval_mul (D : FieldData) (x y : Pair D) : eval D (mul D x y)=eval D x*eval D y := by
  simp only [mul,eval,map_sub,map_add,map_mul]
  linear_combination -(algebraMap D.Fq D.Fq2 x.2)*(algebraMap D.Fq D.Fq2 y.2)*root_relation D

lemma eval_sub (D : FieldData) (x y : Pair D) : eval D (sub D x y)=eval D x-eval D y := by
  simp only [sub,eval,map_sub]
  ring

lemma mod_step (n m : ℕ) : n%2^(m+1)=n%2^m+(if n.testBit m then 2^m else 0) := by
  have hmod : n%2^(m+1)=n%2^m+2^m*(n/2^m%2) := Nat.mod_pow_succ
  have hbit : n.testBit m=decide (n/2^m%2=1) := Nat.testBit_eq_decide_div_mod_eq
  by_cases hb : n.testBit m=true
  · have h1 : n/2^m%2=1 := by rw [hbit] at hb; simpa using hb
    simp only [hmod,hb,if_true,h1,Nat.mul_one]
  · have h0 : n/2^m%2=0 := by
      rcases Nat.mod_two_eq_zero_or_one (n/2^m) with h|h
      · exact h
      · exact False.elim (hb (by rw [hbit]; simpa using h))
    simp only [hmod,hb,Bool.false_eq_true,if_false,h0,Nat.mul_zero]

lemma states_eval (D : FieldData) (x : Pair D) (n m : ℕ) :
    eval D (states D x n m).1=(eval D x)^(2^m) ∧
    eval D (states D x n m).2=(eval D x)^(n%2^m) := by
  induction m with
  | zero=>simp [states,eval_one,Nat.mod_one]
  | succ m ih=>
    constructor
    · change eval D (mul D (states D x n m).1 (states D x n m).1)=_
      rw [eval_mul,ih.1,Nat.pow_succ,pow_mul,pow_two]
    · change eval D (if n.testBit m then mul D (states D x n m).2 (states D x n m).1 else (states D x n m).2)=_
      rw [mod_step]
      by_cases hb : n.testBit m=true
      · simp only [hb,if_true,eval_mul,ih.1,ih.2,pow_add]
      · simp only [hb,Bool.false_eq_true,if_false,ih.2,Nat.add_zero]

lemma power_eval (D : FieldData) (x : Pair D) (n : ℕ) (hn : n < 2^D.labW) :
    eval D (power D x n)=(eval D x)^n := by
  simpa only [power,Nat.mod_eq_of_lt hn] using (states_eval D x n D.labW).2

lemma label_bound (D : FieldData) (u : D.Lab2) : u.val < 2^D.labW :=
  lt_of_lt_of_le (ZMod.val_lt u) (le_trans (Nat.sub_le _ _) (Nat.le_pow_clog (by decide : 1 < 2) _))

lemma pairCode_eval (D : FieldData) (x : Pair D) : pairCode D x=fq2Code D (eval D x) := by
  have hc := coords_eval D x
  have h0 := congrArg (fun p : Pair D=>p.1) hc
  have h1 := congrArg (fun p : Pair D=>p.2) hc
  simp only [coords] at h0 h1
  unfold pairCode fq2Code
  congr 1
  funext i
  rw [h0,h1]

lemma pm_correct (D : FieldData) (x : PMNative D) :
    pm D (pmCoords D x)=pmOutCoords D (pmNative D x) := by
  refine Prod.ext (by rfl) ?_
  apply eval_injective D
  change eval D (mul D (power D (coords D D.h) x.2.1.val) (power D (coords D x.1) x.2.2.val))=
    eval D (coords D (D.h^x.2.1.val*x.1^x.2.2.val))
  rw [eval_mul,power_eval D _ _ (label_bound D x.2.1),power_eval D _ _ (label_bound D x.2.2),
    eval_coords,eval_coords,eval_coords]

lemma es_correct (D : FieldData) (x : ESNative D) :
    es D (esCoords D x)=esCoords D (esNative D x) := by
  refine Prod.ext ?_ (by rfl)
  apply eval_injective D
  change eval D (sub D (coords D x.1) (power D (coords D D.h) x.2.val))=eval D (coords D (x.1-D.h^x.2.val))
  rw [eval_sub,power_eval D _ _ (label_bound D x.2),eval_coords,eval_coords,eval_coords]

end QuadraticPowerMathRL

open QuadraticPowerMathRL

theorem solution (D : FieldData) :
    (∀ z : D.Fq2,eval D (coords D z)=z) ∧
    (∀ x : Pair D,coords D (eval D x)=x) ∧
    (∀ x : Pair D,pairCode D x=fq2Code D (eval D x)) ∧
    (∀ x : PMNative D,pm D (pmCoords D x)=pmOutCoords D (pmNative D x)) ∧
    (∀ x : ESNative D,es D (esCoords D x)=esCoords D (esNative D x)) := by
  exact ⟨eval_coords D,coords_eval D,pairCode_eval D,pm_correct D,es_correct D⟩
