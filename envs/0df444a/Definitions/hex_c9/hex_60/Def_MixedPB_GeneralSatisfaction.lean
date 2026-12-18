-- Prove2me | Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
-- name    : MixedPB_GeneralSatisfaction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:34.894137+00:00
-- url     : https://prove2.me/theorems/c960b1a8-7021-525b-8a0c-53ab37077225
-- title:
--   Positive common additive satisfaction and Strong EJR+
-- statement:
--   Section 7.2 and Definition 11, with positive supporter satisfaction and zero satisfaction off approvals.
-- source:
--   arXiv:2606.23320v2, Section 7.2 and Definition 11, PDFs 17-18

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

namespace MixedPB

open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Section 7.2's additive satisfaction setting. `μ p > 0` is the source-backed
reading needed by the displayed divisions; non-supporters receive zero by
`voterSatisfaction`. -/
structure GeneralSatisfaction (I : Instance n P) where
  μ : P → ℝ
  positive : PositiveSatisfaction I μ

def strongEJRTerm (I : Instance n P) (G : GeneralSatisfaction I)
    (N' : Finset (Fin n)) (p q : P) : ℝ :=
  G.μ q * min
    (I.cost q / (((N' ∩ supporters I q).card : ℝ) * G.μ q))
    (I.cost p / (((N' ∩ supporters I p).card : ℝ) * G.μ p))

/-- Definition 11. -/
def StrongEJRPlus (I : Instance n P) (G : GeneralSatisfaction I)
    (α : ℝ) (Pstar : Finset P) : Prop :=
  ∀ p ∉ Pstar, ∀ N' : Finset (Fin n), (N' ∩ supporters I p).Nonempty →
    ∃ i ∈ N',
      α * I.budget / (n : ℝ) <
        ∑ q ∈ (insert p Pstar) ∩ I.approvals i, strongEJRTerm I G N' p q

end MixedPB


