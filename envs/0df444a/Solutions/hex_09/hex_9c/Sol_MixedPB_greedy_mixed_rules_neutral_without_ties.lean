-- Prove2me | solution 1 for MixedPB.greedy_mixed_rules_neutral_without_ties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:51:50.21592+00:00
-- url     : https://prove2.me/submissions/dbd30681-8680-48bf-99ff-2b0b89a68d18

import Theorems.hex_ab.hex_03.Thm_MixedPB_greedy_rules_neutral
import Theorems.hex_2c.hex_0f.Thm_MixedPB_greedy_outcomes_unique_without_ties
import Theorems.hex_92.hex_9a.Thm_MixedPB_mixed_run_equivariant_under_relabeling_and_budget_change

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p)
    (hinj : Function.Injective fun p => (supporters I p).card)
    (rules : List (VotingRule n P))
    (hR : ∀ R ∈ rules, ∃ v : GreedyVariant, ∀ J B S, IsGreedyOutcome J v B S (R J B S))
    (budgets : List ℝ) (P₀ Pstar : Finset P) :
    MixedRun I' rules budgets (P₀.map σ.toEmbedding) (Pstar.map σ.toEmbedding) ↔
      MixedRun I rules budgets P₀ Pstar := by
  have hsupp : ∀ p, supporters I' (σ p) = supporters I p := by
    intro p; unfold supporters; simp [happ]
  have hinj' : Function.Injective fun q => (supporters I' q).card := by
    intro q₁ q₂ h
    obtain ⟨p₁, rfl⟩ := σ.surjective q₁
    obtain ⟨p₂, rfl⟩ := σ.surjective q₂
    simp only [hsupp] at h
    rw [hinj h]
  have heq : ∀ R ∈ rules, ∀ B S,
      R I' (id B) (S.map σ.toEmbedding) = (R I B S).map σ.toEmbedding := by
    intro R hRm B S
    obtain ⟨v, hv⟩ := hR R hRm
    have h1 := (greedy_rules_neutral I I' σ happ hcost B S (R I B S)).1 v (hv I B S)
    exact (greedy_outcomes_unique_without_ties I').1 hinj' v B _ _ _ (hv I' B _) h1
  have := mixed_run_equivariant_under_relabeling_and_budget_change I I' id σ rules budgets heq
    P₀ Pstar
  rwa [List.map_id] at this
