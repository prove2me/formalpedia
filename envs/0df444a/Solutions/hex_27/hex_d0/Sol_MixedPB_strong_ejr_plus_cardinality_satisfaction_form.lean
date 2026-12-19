-- Prove2me | solution 1 for MixedPB.strong_ejr_plus_cardinality_satisfaction_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:49:51.426541+00:00
-- url     : https://prove2.me/submissions/c0680315-e1f1-4224-9320-cf714b95c9dd

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (hG : ∀ q, G.μ q = 1)
    (α : ℝ) (Pstar : Finset P) :
    StrongEJRPlus I G α Pstar ↔
      ∀ p ∉ Pstar, ∀ N' : Finset (Fin n), (N' ∩ supporters I p).Nonempty →
        ∃ i ∈ N', α * I.budget / (n : ℝ) <
          ∑ q ∈ (insert p Pstar) ∩ I.approvals i,
            min (I.cost q / ((N' ∩ supporters I q).card : ℝ))
              (I.cost p / ((N' ∩ supporters I p).card : ℝ)) := by
  have hterm : ∀ (N' : Finset (Fin n)) (p q : P), strongEJRTerm I G N' p q =
      min (I.cost q / ((N' ∩ supporters I q).card : ℝ))
        (I.cost p / ((N' ∩ supporters I p).card : ℝ)) := by
    intro N' p q
    simp only [strongEJRTerm, hG, mul_one, one_mul]
  simp only [StrongEJRPlus, hterm]
