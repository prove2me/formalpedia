-- Prove2me | solution 1 for MixedPB.null_strong_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:33:29.769026+00:00
-- url     : https://prove2.me/submissions/ba47fa05-b72f-40b6-ae05-898f3a25ae65

import Theorems.hex_96.hex_3e.Thm_MixedPB_theorem_5_strong_ejr_plus_dominated_payments

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
    (pre mesOut : Finset P) (b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α (fun _ => 0) b)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G α final := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  -- voter-specific thresholds
  set E : Fin n → Finset ℝ := fun i =>
    ((I.approvals i).filter fun p => ThresholdEligible I G.μ B_MES pre p).image
      (projectValue I G.μ) with hE
  set w : Fin n → ℝ := fun i => if h : (E i).Nonempty then (E i).max' h else 0 with hwdef
  have hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p ∧
          projectValue I G.μ p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre q →
          projectValue I G.μ q ≤ w i) := by
    intro i
    by_cases h : (E i).Nonempty
    · right
      have hwi : w i = (E i).max' h := by simp only [hwdef, dif_pos h]
      obtain ⟨p, hp, hpv⟩ := Finset.mem_image.1 ((E i).max'_mem h)
      rw [Finset.mem_filter] at hp
      refine ⟨⟨p, hp.1, hp.2, by rw [hwi, hpv]⟩, fun q hq hel => ?_⟩
      rw [hwi]
      exact (E i).le_max' _ (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hel⟩, rfl⟩)
    · left
      refine ⟨fun ⟨p, hp, hel⟩ => h ⟨_, Finset.mem_image.2
        ⟨p, Finset.mem_filter.2 ⟨hp, hel⟩, rfl⟩⟩, by simp only [hwdef, dif_neg h]⟩
  -- minimum voter budget share of the Null profile
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, I.n_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => (0 : ℝ) + b i) hne
  set L := (0 : ℝ) + b j
  have hmin : IsMinimumVoterBudgetShare I (fun _ => 0) b (L * n / I.budget) :=
    ⟨L, ⟨fun i => hj i (Finset.mem_univ i), ⟨j, rfl⟩⟩, rfl⟩
  -- the minimum share is at least α (uniform profile is a competitor)
  have hprofile' := hprofile
  obtain ⟨hα0, _, ⟨⟨hb0, hbsum⟩, M, hM, hMmax⟩⟩ := hprofile
  have hLM : L = M := by
    obtain ⟨h1, k, hk⟩ := hM
    have := h1 j; have := hj k (Finset.mem_univ k); simp only [L] at *; linarith
  have hunif : BudgetProfile I α (fun _ => α * I.budget / n) := by
    refine ⟨fun _ => div_nonneg (mul_nonneg hα0 hB.le) hn.le, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hu : α * I.budget / n ≤ M := by
    have := hMmax _ (0 + α * I.budget / n) hunif ⟨fun _ => le_rfl, ⟨j, rfl⟩⟩
    linarith
  have hαle : α ≤ L * n / I.budget := by
    rw [le_div_iff₀ hB, hLM]
    have := (div_le_iff₀ hn).1 hu
    linarith
  have hvpos : ∀ q, 0 < projectValue I G.μ q := by
    intro q
    unfold projectValue
    have h1 : (0 : ℝ) < ((supporters I q).card : ℝ) := by
      exact_mod_cast (I.support_nonempty q).card_pos
    have := G.positive q; have := I.cost_pos q
    positivity
  have hx : ∀ (i : Fin n) (q : P), 0 ≤ (fun (_ : Fin n) (_ : P) => (0 : ℝ)) i q ∧
      (fun (_ : Fin n) (_ : P) => (0 : ℝ)) i q ≤
        G.μ q / max (projectValue I G.μ q) (w i) := fun i q =>
    ⟨le_rfl, div_nonneg (G.positive q).le ((hvpos q).le.trans (le_max_left _ _))⟩
  have hπ : (fun (_ : Fin n) => (0 : ℝ)) = fun i => ∑ q ∈ pre ∩ I.approvals i,
      (fun (_ : Fin n) (_ : P) => (0 : ℝ)) i q := by
    funext i; simp
  have hS := theorem_5_strong_ejr_plus_dominated_payments I G rules budgets initial final R
    B_MES α (L * n / I.budget) pre mesOut (fun _ => 0) b w hmix hstage hshare hprofile'
    hw (fun _ _ => 0) hx hπ hmin hαle hmes
  intro p hp N' hN
  obtain ⟨i, hi, hlt⟩ := hS p hp N' hN
  refine ⟨i, hi, lt_of_le_of_lt ?_ hlt⟩
  have := mul_le_mul_of_nonneg_right hαle hB.le
  exact div_le_div_of_nonneg_right this hn.le
