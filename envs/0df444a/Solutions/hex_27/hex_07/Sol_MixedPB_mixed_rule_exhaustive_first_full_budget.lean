-- Prove2me | solution 1 for MixedPB.mixed_rule_exhaustive_first_full_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:11:18.272599+00:00
-- url     : https://prove2.me/submissions/425b31aa-3dab-406f-9237-90bffa3dd306

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (R : VotingRule n P) (rs : List (VotingRule n P)) (bs : List ℝ)
    (P₀ Pstar : Finset P) (hR : IsExhaustiveRule R)
    (hexec : IsMixedExecution I (R :: rs) (I.budget :: bs) P₀ Pstar) :
    Pstar = R I I.budget P₀ := by
  classical
  obtain ⟨_, ⟨_, hbud, hpair⟩, hrules, hP₀, hrun⟩ := hexec
  have hB := I.budget_pos
  have hc0 : costSet I P₀ ≤ I.budget := hP₀ I.budget rfl
  have hbs : ∀ b ∈ bs, b = I.budget := by
    intro b hb
    have h1 := (hbud b (List.mem_cons_of_mem _ hb)).2
    have h2 := (List.pairwise_cons.mp hpair).1 b hb
    linarith
  have hadm : AdmissibleRuleInput I I.budget P₀ := ⟨hB, le_rfl, hc0⟩
  have hT := hR.2 I I.budget P₀ hadm
  have hTc := (hR.1 I I.budget P₀ hadm).2
  -- later rules cannot change an exhaustive set at full budget
  have key : ∀ (rs : List (VotingRule n P)) (bs : List ℝ) (S U : Finset P),
      MixedRun I rs bs S U → (∀ b ∈ bs, b = I.budget) → (∀ R' ∈ rs, IsVotingRule R') →
      ExhaustiveAt I I.budget S → costSet I S ≤ I.budget → U = S := by
    intro rs bs S U hrun
    induction hrun with
    | nil S => intros; rfl
    | cons R' B' rs' bs' S T U hstep _ ih =>
      intro hb hr hex hcS
      have hB' : B' = I.budget := hb B' (List.mem_cons_self ..)
      subst hB'
      have hvr := hr R' (List.mem_cons_self ..) I I.budget S ⟨hB, le_rfl, hcS⟩
      have hTS : T = S := by
        rw [hstep]
        apply Finset.Subset.antisymm _ hvr.1
        intro q hq
        by_contra hqS
        have h1 := hex q hqS
        have h2 : costSet I (insert q S) ≤ costSet I (R' I I.budget S) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hq hvr.1)
            (fun p _ _ => (I.cost_pos p).le)
        rw [costSet, Finset.sum_insert hqS] at h2
        have h3 := hvr.2
        unfold costSet at h1
        linarith
      subst hTS
      exact ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
        (fun R'' hR'' => hr R'' (List.mem_cons_of_mem _ hR'')) hex hcS
  cases hrun with
  | cons _ _ _ _ _ T _ hstep hrest =>
    subst hstep
    exact key rs bs _ _ hrest hbs (fun R' hR' => hrules R' (List.mem_cons_of_mem _ hR')) hT hTc
