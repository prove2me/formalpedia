-- Prove2me | Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
-- name    : MixedPB_Efficiency
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:12.259903+00:00
-- url     : https://prove2.me/theorems/7076c215-374f-5d0e-968a-351836269757
-- title:
--   Efficient up to one project (corrected boundary case)
-- statement:
--   An outcome is welfare-optimal at the comparison budget, or becomes welfare-optimal after adding one unselected project; inequalities cross-multiply the source ratio.
-- source:
--   arXiv:2606.23320v2, Definition 2, PDF p. 3

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Definition 2, corrected at the boundary `Pstar = univ` and with the ratio
cross-multiplied: either `Pstar` is already welfare-optimal, or adding one unselected
project makes it welfare-optimal. -/
def EfficientUpToOne (I : Instance n P) (B : ℝ) (Pstar : Finset P) : Prop :=
  (∀ Q, FeasibleAt I B Q → welfare I Q ≤ welfare I Pstar) ∨
    ∃ p ∉ Pstar, ∀ Q, FeasibleAt I B Q → welfare I Q ≤ welfare I (insert p Pstar)

abbrev Efficiency := @EfficientUpToOne

end MixedPB


