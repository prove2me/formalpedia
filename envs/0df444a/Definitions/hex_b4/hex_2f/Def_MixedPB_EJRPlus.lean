-- Prove2me | Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
-- name    : MixedPB_EJRPlus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:45.821376+00:00
-- url     : https://prove2.me/theorems/b42fc634-ea43-5f4c-8ad1-24427e16868d
-- title:
--   EJR+ up to any project
-- statement:
--   Definition 3, read over nonempty voter groups.
-- source:
--   arXiv:2606.23320v2, Definition 3, PDF p. 4

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Definition 3 with the source-backed nonempty-group reading. -/
def EJRPlus (I : Instance n P) (α : ℝ) (Pstar : Finset P) : Prop :=
  ∀ (N' : Finset (Fin n)), N'.Nonempty →
    ∀ p ∈ commonApproved I N' \ Pstar,
      ∃ i ∈ N',
        α * (N'.card : ℝ) * I.budget / (n : ℝ) <
          costSatisfaction I i Pstar + I.cost p

end MixedPB


