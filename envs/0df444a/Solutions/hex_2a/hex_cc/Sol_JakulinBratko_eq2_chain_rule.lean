-- Prove2me | solution 1 for JakulinBratko.eq2_chain_rule
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:23.278324+00:00
-- url     : https://prove2.me/submissions/d5524f1e-4732-44fd-afb3-3c63de5f3959

import Definitions.hex_a0.hex_cc.Def_JakulinBratko_IsLaw
import Definitions.hex_40.hex_fe.Def_JakulinBratko_H
import Definitions.hex_0a.hex_8d.Def_JakulinBratko_condEntSum

set_option autoImplicit false

namespace P2M09d109JakulinChain
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma sum_marg_function (P : (∀ i, α i) → ℝ) (S : Finset ι)
    (f : (∀ i : S, α i) → ℝ) :
    (∑ s, marg P S s * f s) = ∑ a, P a * f (S.restrict a) := by
  classical
  simp only [marg, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp

lemma H_full (P : (∀ i, α i) → ℝ) (S : Finset ι) :
    H P S = -∑ a, P a * Real.logb 2 (marg P S (S.restrict a)) := by
  exact congrArg Neg.neg (sum_marg_function P S (fun s => Real.logb 2 (marg P S s)))

lemma marg_pos_of_pos (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (S : Finset ι) (a : ∀ i, α i) (ha : 0 < P a) :
    0 < marg P S (fun i => a i) := by
  apply lt_of_lt_of_le ha
  exact Finset.single_le_sum (fun b hb => hP.1 b) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)

lemma chain_rule (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (R Y : Finset ι) :
    condEntSum P R Y = H P (R ∪ Y) - H P Y := by
  classical
  unfold condEntSum
  rw [sum_marg_function, H_full, H_full]
  change -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i) / marg P Y (fun i => a i))) =
    -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)))
  have hsum : (∑ a, P a * Real.logb 2
      (marg P (R ∪ Y) (fun i => a i) / marg P Y (fun i => a i))) =
      (∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
        ∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hzero : P a = 0
    · simp [hzero]
    · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hzero)
      rw [Real.logb_div (ne_of_gt (marg_pos_of_pos P hP (R ∪ Y) a hp))
        (ne_of_gt (marg_pos_of_pos P hP Y a hp))]
      ring
  rw [hsum]
  ring


end P2M09d109JakulinChain
open JakulinBratko


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (R Y : Finset ι) (hRY : Disjoint R Y) :
    condEntSum P R Y = H P (R ∪ Y) - H P Y := by
  exact P2M09d109JakulinChain.chain_rule P hP R Y



#print axioms solution
