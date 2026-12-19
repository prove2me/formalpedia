-- Prove2me | solution 1 for MixedPB.large_tie_greedy_outcome_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:47:08.594057+00:00
-- url     : https://prove2.me/submissions/1e655d69-da21-4d7d-ace5-b9ab8017b257

import Theorems.hex_86.hex_ba.Thm_MixedPB_large_tie_greedy_outcome_exists

set_option autoImplicit false

open MixedPB

namespace LargeTieExU

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma tie_eq (I : Instance n P)
    (hinj : Function.Injective fun p => ((supporters I p).card, I.cost p))
    (B : ℝ) (S : Finset P) (p q : P) (hp : LargeProjectTie I B S p)
    (hq : LargeProjectTie I B S q) : p = q := by
  have hc : (supporters I p).card = (supporters I q).card :=
    le_antisymm (hq.1.2 p hp.1.1) (hp.1.2 q hq.1.1)
  have hk : I.cost p = I.cost q := le_antisymm (hq.2 p hp.1) (hp.2 q hq.1)
  exact hinj (Prod.ext hc hk)

lemma unique (I : Instance n P)
    (hinj : Function.Injective fun p => ((supporters I p).card, I.cost p)) (B : ℝ) :
    ∀ S T, LargeTieGreedyRun I B S T → ∀ T', LargeTieGreedyRun I B S T' → T = T' := by
  intro S T h
  induction h with
  | stop S hex =>
      intro T' h'
      cases h' with
      | stop _ _ => rfl
      | step _ _ q hq _ => exact absurd hq.1.1.2 (not_le.2 (hex q hq.1.1.1))
  | step S T p hp _ ih =>
      intro T' h'
      cases h' with
      | stop _ hex => exact absurd hp.1.1.2 (not_le.2 (hex p hp.1.1.1))
      | step _ _ q hq hrest' =>
          rw [tie_eq I hinj B S q p hq hp] at hrest'
          exact ih T' hrest'

end LargeTieExU

open LargeTieExU in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (hinj : Function.Injective fun p => ((supporters I p).card, I.cost p))
    (B_G : ℝ) (P₀ : Finset P) :
    ∃! Pstar, IsLargeTieGreedyOutcome I B_G P₀ Pstar ∧ IsGreedyOutcome I .standard B_G P₀ Pstar := by
  obtain ⟨⟨T, hT⟩, hG⟩ := large_tie_greedy_outcome_exists I B_G P₀
  exact ⟨T, ⟨hT, hG T hT⟩, fun T' hT' => (unique I hinj B_G P₀ T hT T' hT'.1).symm⟩
