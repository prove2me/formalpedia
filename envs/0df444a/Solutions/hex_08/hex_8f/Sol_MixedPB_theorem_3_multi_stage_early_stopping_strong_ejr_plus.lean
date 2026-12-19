-- Prove2me | solution 1 for MixedPB.theorem_3_multi_stage_early_stopping_strong_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:46:41.681481+00:00
-- url     : https://prove2.me/submissions/a6dea395-7396-4b8d-9740-4cd12bfa9453

import Theorems.hex_15.hex_43.Thm_MixedPB_theorem_3_early_stopping_strong_ejr_plus

set_option autoImplicit false

open MixedPB

namespace T3MES

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma compose_es (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (S T U : Finset P)
    (h1 : GreedyRun I B₁ .earlyStopping S T) (h2 : GreedyRun I B₂ .earlyStopping T U) :
    GreedyRun I B₂ .earlyStopping S U := by
  induction h1 with
  | stop _ _ => exact h2
  | stop_early _ _ _ _ _ => exact h2
  | step_standard _ _ _ hv _ _ _ => cases hv
  | step_early S T p _ hmax haff _ ih =>
      exact GreedyRun.step_early S U p rfl hmax (haff.trans hB) (ih h2)

lemma run_length (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U : Finset P)
    (h : MixedRun I rs bs S U) : rs.length = bs.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => simp [ih]

lemma run_det (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U U' : Finset P)
    (h : MixedRun I rs bs S U) (h' : MixedRun I rs bs S U') : U = U' := by
  induction h generalizing U' with
  | nil _ => cases h'; rfl
  | cons R B rs bs S T U hstep hrest ih =>
      cases h' with
      | cons _ _ _ _ _ T' _ hstep' hrest' =>
          subst hstep; subst hstep'; exact ih U' hrest'

lemma run_split (I : Instance n P) (rs₁ rs₂ : List (VotingRule n P)) (bs₁ bs₂ : List ℝ)
    (hlen : rs₁.length = bs₁.length) (S U : Finset P)
    (h : MixedRun I (rs₁ ++ rs₂) (bs₁ ++ bs₂) S U) :
    ∃ M, MixedRun I rs₁ bs₁ S M ∧ MixedRun I rs₂ bs₂ M U := by
  induction rs₁ generalizing bs₁ S with
  | nil =>
      cases bs₁ with
      | nil => exact ⟨S, MixedRun.nil S, by simpa using h⟩
      | cons _ _ => simp at hlen
  | cons R rs ih =>
      cases bs₁ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.cons_append] at h
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              obtain ⟨M, h1, h2⟩ := ih bs (by simpa using hlen) T hrest
              exact ⟨M, MixedRun.cons R b rs bs S T M hstep h1, h2⟩

lemma chain_es (I : Instance n P) (Rs : List (VotingRule n P))
    (hR : ∀ R ∈ Rs, ∀ B S, GreedyRun I B .earlyStopping S (R I B S))
    (G : VotingRule n P) (hG : ∀ B S, GreedyRun I B .earlyStopping S (G I B S))
    (bs : List ℝ) (B : ℝ) (hsched : (bs ++ [B]).Pairwise (· ≤ ·))
    (S U : Finset P) (h : MixedRun I (Rs ++ [G]) (bs ++ [B]) S U) :
    GreedyRun I B .earlyStopping S U := by
  induction Rs generalizing bs S with
  | nil =>
      cases bs with
      | nil =>
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              cases hrest
              subst hstep
              exact hG B S
      | cons b bs' =>
          have := run_length I _ _ _ _ h
          simp at this
  | cons R Rs' ih =>
      cases bs with
      | nil =>
          have := run_length I _ _ _ _ h
          simp at this
      | cons b bs' =>
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              rw [List.cons_append, List.pairwise_cons] at hsched
              have hbB : b ≤ B := hsched.1 B (by simp)
              have hT := ih (fun R' hR' => hR R' (by simp [hR'])) bs' hsched.2 T hrest
              subst hstep
              exact compose_es I b B hbB S _ U (hR R (by simp) b S) hT

lemma run_feasible (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) (hS : costSet I S ≤ B) : costSet I T ≤ B := by
  induction h with
  | stop _ _ => exact hS
  | stop_early _ _ _ _ _ => exact hS
  | step_standard S T p _ hmax _ ih =>
      apply ih
      have h2 := hmax.1.2
      unfold costSet at h2 ⊢; rw [Finset.sum_insert hmax.1.1]; linarith
  | step_early S T p _ hmax haff _ ih =>
      apply ih
      unfold costSet at haff ⊢; rw [Finset.sum_insert hmax.1]; linarith

end T3MES

open T3MES Classical in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Rs : List (VotingRule n P)) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (bs : List ℝ) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hES : ∀ R ∈ Rs ++ [GreedyR], ∀ B S, IsGreedyOutcome I .earlyStopping B S (R I B S))
    (hmix : IsMixedExecution I (Rs ++ GreedyR :: MESR :: later)
      (bs ++ B_G :: B_MES :: laterBudgets) ∅ final)
    (hpre : MixedRun I (Rs ++ [GreedyR]) (bs ++ [B_G]) ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ αE final := by
  obtain ⟨hlen, ⟨_, hpos, hpw⟩, hvr, _, hrun⟩ := hmix
  have hlen1 : (Rs ++ [GreedyR]).length = (bs ++ [B_G]).length := run_length I _ _ _ _ hpre
  have hlen0 : Rs.length = bs.length := by simpa using hlen1
  -- split the full run after the Greedy stages
  have hrun' : MixedRun I ((Rs ++ [GreedyR]) ++ MESR :: later)
      ((bs ++ [B_G]) ++ B_MES :: laterBudgets) ∅ final := by simpa using hrun
  obtain ⟨M, hM1, hM2⟩ := run_split I _ _ _ _ hlen1 ∅ final hrun'
  have hMpre : M = pre := run_det I _ _ _ _ _ hM1 hpre
  subst hMpre
  -- the schedule restricted to the Greedy stages
  have hsuf : List.Sublist (B_G :: B_MES :: laterBudgets) (bs ++ B_G :: B_MES :: laterBudgets) :=
    List.sublist_append_right _ _
  have hpre_sched : (bs ++ [B_G]).Pairwise (· ≤ ·) := by
    have hsub : List.Sublist (bs ++ [B_G]) (bs ++ B_G :: B_MES :: laterBudgets) := by
      apply List.Sublist.append_left
      simp
    exact hpw.sublist hsub
  have hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ M :=
    chain_es I Rs (fun R hR => hES R (by simp [hR])) GreedyR
      (fun B S => hES GreedyR (by simp) B S) bs B_G hpre_sched ∅ M hM1
  have hBG : 0 < B_G := (hpos B_G (by simp)).1
  -- a single-stage Greedy rule producing M
  let G' : VotingRule n P := fun I' B S => if I' = I ∧ B = B_G ∧ S = ∅ then M else S
  have hG'val : G' I B_G ∅ = M := by simp [G']
  have hG'rule : IsVotingRule G' := by
    intro I' B S hadm
    by_cases hc : I' = I ∧ B = B_G ∧ S = ∅
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      rw [hG'val]
      refine ⟨Finset.empty_subset _, run_feasible I' B .earlyStopping ∅ M hgreedy ?_⟩
      simp [costSet]; exact hBG.le
    · simp only [G', if_neg hc]
      exact ⟨subset_rfl, hadm.2.2⟩
  have hmix' : IsMixedExecution I (G' :: MESR :: later) (B_G :: B_MES :: laterBudgets) ∅ final := by
    refine ⟨?_, ⟨by simp, fun B hB => hpos B (hsuf.subset hB), hpw.sublist hsuf⟩, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hR
      · exact hG'rule
      · exact hvr R (List.mem_append_right _ (List.mem_cons_of_mem _ hR))
    · intro B hB
      simp at hB; subst hB; simp [costSet]; exact hBG.le
    · exact MixedRun.cons G' B_G _ _ ∅ M final hG'val.symm hM2
  exact theorem_3_early_stopping_strong_ejr_plus I G' MESR later B_G B_MES laterBudgets
    M mesOut final π b αE hmix' hG'val hgreedy hmesRule hequal hprofile hmin hmes
