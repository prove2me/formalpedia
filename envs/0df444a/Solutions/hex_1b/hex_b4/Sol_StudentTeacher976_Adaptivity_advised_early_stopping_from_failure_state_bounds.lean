-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_early_stopping_from_failure_state_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:06:05.87547+00:00
-- url     : https://prove2.me/submissions/269665a9-973c-4618-aafe-58afad130fc7

import Theorems.hex_5d.hex_3a.Thm_StudentTeacher976_Adaptivity_advised_early_stopping_with_prefix_orbit_bounds
import Theorems.hex_a2.hex_a3.Thm_StudentTeacher976_Adaptivity_uniform_advised_word_output_polynomial_bound

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedFailureStateStopping
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)
private theorem poly_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

theorem uniform (i : ℕ) (F C : Word → Word)
    (hF : InFPAdvice i F) (hC : InFPAdvice i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,
      (∀ k≤j,(C (F^[k] (prep x).2)).headD false=false) →
      (F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFPAdvice i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by
  obtain ⟨Q,hQ⟩ := uniform_advised_word_output_polynomial_bound hF
  have hinit : ComputableTidilyInPolyTime (fun x => (prep x).2) encBits encBits :=
    (ComputableTidilyInPolyTime.snd encUnary encBits).comp hp
  obtain ⟨I,hI⟩ := hinit.polyBounded_length.exists_polynomial
  simp only [encBits_apply] at hI
  let A := I+Q.comp B
  have hprefix : ∀ x∈D,∀ j≤(prep x).1,
      (∀ k<j,(C (F^[k] (prep x).2)).headD false=false) →
      (F^[j] (prep x).2).length≤A.eval x.length := by
    intro x hx j hj hn
    cases j with
    | zero =>
      change (prep x).2.length≤A.eval x.length
      simp only [A,Polynomial.eval_add,Polynomial.eval_comp]
      exact (hI x).trans (Nat.le_add_right _ _)
    | succ j =>
      have hprev : (F^[j] (prep x).2).length≤B.eval x.length :=
        horbit x hx j (by omega) (fun k hk => hn k (by omega))
      have hb := (hQ (F^[j] (prep x).2)).trans (poly_mono Q hprev)
      rw [Function.iterate_succ_apply']
      simp only [A,Polynomial.eval_add,Polynomial.eval_comp]
      exact hb.trans (Nat.le_add_left _ _)
  exact advised_early_stopping_with_prefix_orbit_bounds i F C hF hC prep hp A D hprefix
end StudentTeacher976.Adaptivity.AdvisedFailureStateStopping
end

section
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (F C : Word → Word)
    (hF : InFPAdvice i F) (hC : InFPAdvice i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,
      (∀ k≤j,(C (F^[k] (prep x).2)).headD false=false) →
      (F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFPAdvice i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := AdvisedFailureStateStopping.uniform i F C hF hC prep hp B D horbit
end
