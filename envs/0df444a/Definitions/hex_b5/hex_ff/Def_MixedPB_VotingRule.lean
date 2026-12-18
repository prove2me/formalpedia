-- Prove2me | Definitions.hex_b5.hex_ff.Def_MixedPB_VotingRule
-- name    : MixedPB_VotingRule
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:57.233959+00:00
-- url     : https://prove2.me/theorems/b5ff9fb5-a52a-507a-9dfe-ea08df630016
-- title:
--   Voting rules with rule budgets and pre-selected projects
-- statement:
--   Definition 1, including retention of the pre-selected set and feasibility at the rule budget.
-- source:
--   arXiv:2606.23320v2, Definition 1, PDF p. 3

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- A rule receives the instance, its rule budget, and the already selected projects. -/
abbrev VotingRule (n : ℕ) (P : Type*) [Fintype P] [DecidableEq P] :=
  Instance n P → ℝ → Finset P → Finset P

def AdmissibleRuleInput (I : Instance n P) (B_R : ℝ) (P₀ : Finset P) : Prop :=
  0 < B_R ∧ B_R ≤ I.budget ∧ costSet I P₀ ≤ B_R

/-- Definition 1: a voting rule retains `P₀` and respects its rule budget on every
admissible input. -/
def IsVotingRule (R : VotingRule n P) : Prop :=
  ∀ (I : Instance n P) B_R P₀, AdmissibleRuleInput I B_R P₀ →
    P₀ ⊆ R I B_R P₀ ∧ costSet I (R I B_R P₀) ≤ B_R

def IsExhaustiveRule (R : VotingRule n P) : Prop :=
  IsVotingRule R ∧
    ∀ (I : Instance n P) B_R P₀, AdmissibleRuleInput I B_R P₀ →
      ExhaustiveAt I B_R (R I B_R P₀)

end MixedPB


