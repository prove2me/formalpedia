-- Prove2me | solution 1 for MindUploadingTheory.value_learning_and_self_modification_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:11:20.810597+00:00
-- url     : https://prove2.me/submissions/5aa46864-4e53-4909-9009-a85e26fab739

import Definitions.hex_56.hex_ec.Def_MUT_ValueUpdateFidelity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators
open MindUploadingTheory

theorem solution
    {V V' E A M W : Type} [Fintype A] [Fintype M] [Nonempty M] [Fintype W]
    (original : MUTValueModel V E A M) (replica : MUTValueModel V' E A M)
    (R : V → V' → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ v, IsFiniteLaw (original.preference v))
    (hp' : ∀ v', IsFiniteLaw (replica.preference v'))
    (hobs : ∀ v v', R v v' →
      finiteTV (original.preference v) (replica.preference v') ≤ ε)
    (hG : ∀ v v', R v v' → ∀ e, R (original.update v e) (replica.update v' e))
    (hM : ∀ v v', R v v' → ∀ m, R (original.modify m v) (replica.modify m v'))
    (ρ : W → ℝ) (hρ : IsFiniteLaw ρ) (words : W → List E)
    (U : W → A → ℝ) (hU : ∀ w a, 0 ≤ U w a ∧ U w a ≤ 1)
    (v : V) (v' : V') (hR : R v v') :
    ∀ history : List E,
      let x := mutValueRun original.update v history
      let x' := mutValueRun replica.update v' history
      let u := mutSelfValue original ρ words U x
      let u' := mutSelfValue replica ρ words U x'
      (∀ m w, finiteTV
        (original.preference (mutValueRun original.update (original.modify m x) (words w)))
        (replica.preference (mutValueRun replica.update (replica.modify m x') (words w))) ≤ ε) ∧
      (∀ m, |u m - u' m| ≤ ε) ∧
      (∃ chosen, mutValueBest u' chosen) ∧
      (∀ chosen, mutValueBest u' chosen → ∀ m, u m - u chosen ≤ 2 * ε) ∧
      (∀ best, (∀ m, m ≠ best → 2 * ε < u best - u m) →
        ∀ chosen, mutValueBest u' chosen → chosen = best) := by
  have runR : ∀ (h : List E) (a : V) (b : V'), R a b →
      R (mutValueRun original.update a h) (mutValueRun replica.update b h) := by
    intro h
    induction h with
    | nil => intro a b hab; exact hab
    | cons e h ih =>
      intro a b hab
      exact ih _ _ (hG a b hab e)
  have tvb : ∀ (p q : A → ℝ), IsFiniteLaw p → IsFiniteLaw q → ∀ w,
      |∑ a, p a * U w a - ∑ a, q a * U w a| ≤ finiteTV p q := by
    intro p q hp hq w
    have h1 : ∑ a, p a * U w a - ∑ a, q a * U w a = ∑ a, (p a - q a) * (U w a - 1/2) := by
      have : ∑ a, (p a - q a) * (U w a - 1/2) = (∑ a, p a * U w a - ∑ a, q a * U w a) - (1/2) * (∑ a, p a - ∑ a, q a) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [this, hp.2, hq.2]; ring
    rw [h1, finiteTV]
    calc |∑ a, (p a - q a) * (U w a - 1/2)| ≤ ∑ a, |(p a - q a) * (U w a - 1/2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |p a - q a| * (1/2) := by
        apply Finset.sum_le_sum; intro a _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [(hU w a).1, (hU w a).2]
      _ = (∑ a, |p a - q a|) / 2 := by rw [← Finset.sum_mul]; ring
  intro history x x' u u'
  have hx : R x x' := runR history v v' hR
  have part1 : ∀ m w, finiteTV
        (original.preference (mutValueRun original.update (original.modify m x) (words w)))
        (replica.preference (mutValueRun replica.update (replica.modify m x') (words w))) ≤ ε := by
    intro m w
    exact hobs _ _ (runR (words w) _ _ (hM x x' hx m))
  have part2 : ∀ m, |u m - u' m| ≤ ε := by
    intro m
    simp only [u, u', mutSelfValue]
    rw [← Finset.sum_sub_distrib]
    calc |∑ w, (ρ w * ∑ a, original.preference (mutValueRun original.update (original.modify m x) (words w)) a * U w a -
            ρ w * ∑ a, replica.preference (mutValueRun replica.update (replica.modify m x') (words w)) a * U w a)|
          ≤ ∑ w, |ρ w * ∑ a, original.preference (mutValueRun original.update (original.modify m x) (words w)) a * U w a -
            ρ w * ∑ a, replica.preference (mutValueRun replica.update (replica.modify m x') (words w)) a * U w a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w, ρ w * ε := by
          apply Finset.sum_le_sum; intro w _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hρ.1 w)]
          apply mul_le_mul_of_nonneg_left _ (hρ.1 w)
          exact (tvb _ _ (hp _) (hp' _) w).trans (part1 m w)
      _ = ε := by rw [← Finset.sum_mul, hρ.2, one_mul]
  have part4 : ∀ chosen, mutValueBest u' chosen → ∀ m, u m - u chosen ≤ 2 * ε := by
    intro chosen hc m
    have a1 := abs_le.1 (part2 m)
    have a2 := abs_le.1 (part2 chosen)
    have := hc m
    linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨part1, part2, ?_, part4, ?_⟩
  · obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ u' Finset.univ_nonempty
    exact ⟨c, fun n => hc n (Finset.mem_univ n)⟩
  · intro best hbest chosen hc
    by_contra hne
    have h1 := hbest chosen hne
    have h2 := part4 chosen hc best
    linarith


