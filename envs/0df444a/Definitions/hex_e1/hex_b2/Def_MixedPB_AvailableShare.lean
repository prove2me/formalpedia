-- Prove2me | Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
-- name    : MixedPB_AvailableShare
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:45.735087+00:00
-- url     : https://prove2.me/theorems/e1b237b1-6f30-5910-b0f6-d35c44dad29e
-- title:
--   Available budget share of a constituent rule
-- statement:
--   The available share is `(B_k-c(P_{k-1}))/B`.
-- source:
--   arXiv:2606.23320v2, Definition 5, PDF p. 4

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Definition 5: the fraction of the instance budget still available at a stage. -/
def AvailableShare (I : Instance n P) (B : ℝ) (pre : Finset P) (α : ℝ) : Prop :=
  α = (B - costSet I pre) / I.budget

end MixedPB


