-- Prove2me | Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
-- name    : MixedPB_EqualSplit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:01.185484+00:00
-- url     : https://prove2.me/theorems/b56bb8a3-e332-516c-8ca0-6af841eb4c36
-- title:
--   Equal-Split pre-allocation
-- statement:
--   Each pre-selected project's cost is divided equally among its nonempty supporter set.
-- source:
--   arXiv:2606.23320v2, Method 3, PDF p. 8

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

noncomputable section

namespace MixedPB

open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Method 3.  The support cardinality is nonzero by `Instance.support_nonempty`. -/
def equalSplitPayment (I : Instance n P) (P₀ : Finset P) (i : Fin n) : ℝ :=
  ∑ p ∈ P₀ ∩ I.approvals i, I.cost p / ((supporters I p).card : ℝ)

def IsEqualSplitPayment (I : Instance n P) (P₀ : Finset P) (π : Fin n → ℝ) : Prop :=
  π = equalSplitPayment I P₀

abbrev EqualSplit := @IsEqualSplitPayment

end MixedPB


