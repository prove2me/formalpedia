-- Prove2me | Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
-- name    : MixedPB_EJRPlusK
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:36.839339+00:00
-- url     : https://prove2.me/theorems/56cb10c6-bbc9-5694-a580-b8e8d6526854
-- title:
--   Alpha-budget EJR+ up to any k projects
-- statement:
--   Definition 8 over nonempty voter groups and exactly `k` commonly approved unselected projects.
-- source:
--   arXiv:2606.23320v2, Definition 8, PDF p. 9

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Definition 8 with the nonempty-group reading.  The set `Q` has exactly `k`
commonly approved unselected projects. -/
def EJRPlusK (I : Instance n P) (α : ℝ) (k : ℕ) (Pstar : Finset P) : Prop :=
  ∀ (N' : Finset (Fin n)), N'.Nonempty →
    ∀ Q : Finset P, Q ⊆ commonApproved I N' \ Pstar → Q.card = k →
      ∃ i ∈ N',
        α * (N'.card : ℝ) * I.budget / (n : ℝ) <
          costSatisfaction I i Pstar + costSet I Q

end MixedPB


