-- Prove2me | solution 1 for MixedPB.voter_specific_value_based_maximizes_share_among_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:20:24.88899+00:00
-- url     : https://prove2.me/submissions/0c51b16c-cc3e-441b-971b-100c36e3f918

import Theorems.hex_0f.hex_d5.Thm_MixedPB_min_share_mono_of_payments_le
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (α : ℝ) (pre : Finset P) (w : Fin n → ℝ)
    (x : Fin n → P → ℝ)
    (hx : ∀ i q, x i q ≤ μ q / max (projectValue I μ q) (w i))
    (b bV : Fin n → ℝ) (s sV : ℝ)
    (hb : IsRebalanced I α (fun i => ∑ q ∈ pre ∩ I.approvals i, x i q) b)
    (hbV : IsRebalanced I α
      (fun i => ∑ q ∈ pre ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) bV)
    (hs : IsMinimumVoterBudgetShare I (fun i => ∑ q ∈ pre ∩ I.approvals i, x i q) b s)
    (hsV : IsMinimumVoterBudgetShare I
      (fun i => ∑ q ∈ pre ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) bV sV) :
    s ≤ sV :=
  min_share_mono_of_payments_le I α _ _ b bV
    (fun i => Finset.sum_le_sum fun q _ => hx i q) hb hbV I.budget_pos s sV hs hsV
