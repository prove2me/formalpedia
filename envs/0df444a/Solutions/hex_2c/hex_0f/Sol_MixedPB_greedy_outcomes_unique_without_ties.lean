-- Prove2me | solution 1 for MixedPB.greedy_outcomes_unique_without_ties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:42:56.029924+00:00
-- url     : https://prove2.me/submissions/037e4776-b67e-41ff-b546-ec77130352e6

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB

namespace GreedyUnique

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I : Instance n P) (hinj : Function.Injective fun p => (supporters I p).card)
include hinj

lemma maxU_eq (S : Finset P) (p q : P) (hp : MaxSupportUnselected I S p)
    (hq : MaxSupportUnselected I S q) : p = q :=
  hinj (le_antisymm (hq.2 p hp.1) (hp.2 q hq.1))

lemma maxA_eq (B : ℝ) (S : Finset P) (p q : P) (hp : MaxSupportAffordable I B S p)
    (hq : MaxSupportAffordable I B S q) : p = q :=
  hinj (le_antisymm (hq.2 p hp.1) (hp.2 q hq.1))

lemma greedy_unique (B : ℝ) (v : GreedyVariant) :
    ∀ S T, GreedyRun I B v S T → ∀ T', GreedyRun I B v S T' → T = T' := by
  intro S T h
  induction h with
  | stop S hex =>
      intro T' h'
      cases h' with
      | stop _ _ => rfl
      | stop_early _ _ _ _ _ => rfl
      | step_standard _ _ q _ hmax _ =>
          exact absurd hmax.1.2 (not_le.2 (hex q hmax.1.1))
      | step_early _ _ q _ hmax haff _ =>
          exact absurd haff (not_le.2 (hex q hmax.1))
  | stop_early S p hv hmax hunaff =>
      intro T' h'
      cases h' with
      | stop _ _ => rfl
      | stop_early _ _ _ _ _ => rfl
      | step_standard _ _ q hv' _ _ => exact absurd (hv.symm.trans hv') (by decide)
      | step_early _ _ q _ hmax' haff _ =>
          rw [maxU_eq I hinj S q p hmax' hmax] at haff
          exact absurd haff (not_le.2 hunaff)
  | step_standard S T p hv hmax _ ih =>
      intro T' h'
      cases h' with
      | stop _ hex => exact absurd hmax.1.2 (not_le.2 (hex p hmax.1.1))
      | stop_early _ _ hv' _ _ => exact absurd (hv.symm.trans hv') (by decide)
      | step_standard _ _ q _ hmax' hrest' =>
          rw [maxA_eq I hinj B S q p hmax' hmax] at hrest'
          exact ih T' hrest'
      | step_early _ _ q hv' _ _ _ => exact absurd (hv.symm.trans hv') (by decide)
  | step_early S T p hv hmax haff _ ih =>
      intro T' h'
      cases h' with
      | stop _ hex => exact absurd haff (not_le.2 (hex p hmax.1))
      | stop_early _ q _ hmax' hunaff' =>
          rw [maxU_eq I hinj S q p hmax' hmax] at hunaff'
          exact absurd haff (not_le.2 hunaff')
      | step_standard _ _ q hv' _ _ => exact absurd (hv.symm.trans hv') (by decide)
      | step_early _ _ q _ hmax' _ hrest' =>
          rw [maxU_eq I hinj S q p hmax' hmax] at hrest'
          exact ih T' hrest'

end

lemma value_greedy_unique (I : Instance n P) (μ : P → ℝ)
    (hinj : Function.Injective (projectValue I μ)) (B : ℝ) :
    ∀ S T, ValueGreedyRun I μ B S T → ∀ T', ValueGreedyRun I μ B S T' → T = T' := by
  intro S T h
  induction h with
  | stop S hex =>
      intro T' h'
      cases h' with
      | stop _ _ => rfl
      | step _ _ q haff _ _ => exact absurd haff.2 (not_le.2 (hex q haff.1))
  | step S T p haff hmax _ ih =>
      intro T' h'
      cases h' with
      | stop _ hex => exact absurd haff.2 (not_le.2 (hex p haff.1))
      | step _ _ q haff' hmax' hrest' =>
          have : q = p := hinj (le_antisymm (hmax q haff') (hmax' p haff))
          rw [this] at hrest'
          exact ih T' hrest'

end GreedyUnique

open GreedyUnique in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    ((Function.Injective fun p => (supporters I p).card) →
      ∀ (v : GreedyVariant) (B : ℝ) (P₀ T T' : Finset P),
        IsGreedyOutcome I v B P₀ T → IsGreedyOutcome I v B P₀ T' → T = T') ∧
    ∀ μ : P → ℝ, Function.Injective (projectValue I μ) →
      ∀ (B : ℝ) (P₀ T T' : Finset P),
        IsValueGreedyOutcome I μ B P₀ T → IsValueGreedyOutcome I μ B P₀ T' → T = T' :=
  ⟨fun hinj v B P₀ T T' h h' => greedy_unique I hinj B v P₀ T h T' h',
    fun μ hinj B P₀ T T' h h' => value_greedy_unique I μ hinj B P₀ T h T' h'⟩
