-- Prove2me | solution 1 for MixedPB.theorem_3_fails_for_groups_of_three
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:51:00.627815+00:00
-- url     : https://prove2.me/submissions/4cec382d-9b2f-4341-9b00-3b6976f587d6

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

namespace MixedPB

namespace T33

/-! Projects (`Fin 6`): `0 = p₁` (1), `1 = p₂` (1), `2 = F` (3/2), `3 = q` (99/100),
`4 = E` (5/2), `5 = G` (18/5).
Voters (`Fin 9`): `0 = j`, `1,2 = a`, `3,4` approve `F`, `5 = o` approves `E, G`,
`6,7` approve `G`, `8` approves nothing. -/

def A : Fin 9 → Finset (Fin 6) :=
  ![{0, 1, 2, 3}, {0, 1, 4}, {0, 1, 4}, {2}, {2}, {4, 5}, {5}, {5}, ∅]

noncomputable def c : Fin 6 → ℝ := ![1, 1, 3 / 2, 99 / 100, 5 / 2, 18 / 5]

theorem c_pos (p : Fin 6) : 0 < c p := by
  fin_cases p <;> simp [c] <;> norm_num

theorem supp_ne (p : Fin 6) : (Finset.univ.filter fun i => p ∈ A i).Nonempty := by
  revert p; decide

noncomputable def I0 : Instance 9 (Fin 6) where
  budget := 27 / 2
  approvals := A
  cost := c
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := c_pos
  support_nonempty := supp_ne

theorem I0_app : I0.approvals = A := rfl
theorem I0_cost : I0.cost = c := rfl
theorem I0_budget : I0.budget = 27 / 2 := rfl

theorem supp_0 : supporters I0 0 = {0, 1, 2} := by rw [supporters, I0_app]; decide
theorem supp_1 : supporters I0 1 = {0, 1, 2} := by rw [supporters, I0_app]; decide
theorem supp_2 : supporters I0 2 = {0, 3, 4} := by rw [supporters, I0_app]; decide
theorem supp_3 : supporters I0 3 = {0} := by rw [supporters, I0_app]; decide
theorem supp_4 : supporters I0 4 = {1, 2, 5} := by rw [supporters, I0_app]; decide
theorem supp_5 : supporters I0 5 = {5, 6, 7} := by rw [supporters, I0_app]; decide

theorem supp_card_le (p : Fin 6) : (supporters I0 p).card ≤ 3 := by
  rw [supporters, I0_app]; revert p; decide

def pre : Finset (Fin 6) := {2, 3, 5}
def fin4 : Finset (Fin 6) := {2, 3, 4, 5}

theorem costSet_pre : costSet I0 pre = 609 / 100 := by
  simp [costSet, pre, I0_cost, c]; norm_num

/-! ### Greedy (standard): `G`, then `F` (tied with `p₁, p₂` at support 3, broken towards the
larger project), then the single-supporter project `q`. -/

theorem greedy : IsGreedyOutcome I0 .standard (1219 / 200) ∅ pre := by
  have h1 : insert (5 : Fin 6) (∅ : Finset (Fin 6)) = {5} := by decide
  have h2 : insert (2 : Fin 6) ({5} : Finset (Fin 6)) = {2, 5} := by decide
  have h3 : insert (3 : Fin 6) ({2, 5} : Finset (Fin 6)) = pre := by decide
  refine GreedyRun.step_standard _ _ 5 rfl ⟨⟨by simp, by simp [costSet, I0_cost, c]; norm_num⟩,
    fun q _ => by rw [supp_5]; exact supp_card_le q⟩ ?_
  rw [h1]
  refine GreedyRun.step_standard _ _ 2 rfl ⟨⟨by decide, by simp [costSet, I0_cost, c]; norm_num⟩,
    fun q _ => by rw [supp_2]; exact supp_card_le q⟩ ?_
  rw [h2]
  refine GreedyRun.step_standard _ _ 3 rfl ⟨⟨by decide, by
    rw [costSet, Finset.sum_pair (by decide)]; simp [I0_cost, c]; norm_num⟩, fun q hq => ?_⟩ ?_
  · have hq2 := hq.2
    have hq1 := hq.1
    rw [costSet, Finset.sum_pair (by decide)] at hq2
    fin_cases q
    · simp [I0_cost, c] at hq2; norm_num at hq2
    · simp [I0_cost, c] at hq2; norm_num at hq2
    · exact absurd (by decide) hq1
    · exact le_rfl
    · simp [I0_cost, c] at hq2; norm_num at hq2
    · exact absurd (by decide) hq1
  · rw [h3]
    apply GreedyRun.stop
    intro p hp
    rw [costSet_pre]
    fin_cases p
    · simp [I0_cost, c]; norm_num
    · simp [I0_cost, c]; norm_num
    · exact absurd (by decide) hp
    · exact absurd (by decide) hp
    · simp [I0_cost, c]; norm_num
    · exact absurd (by decide) hp

/-! ### Equal-Split and rebalancing (water level `L = 3/2`, so `α_ES = 1`). -/

noncomputable def π0 : Fin 9 → ℝ := equalSplitPayment I0 pre
noncomputable def πv : Fin 9 → ℝ := ![149 / 100, 0, 0, 1 / 2, 1 / 2, 6 / 5, 6 / 5, 6 / 5, 0]
noncomputable def b0 : Fin 9 → ℝ := ![1 / 100, 3 / 2, 3 / 2, 1, 1, 3 / 10, 3 / 10, 3 / 10, 3 / 2]

theorem π0_val : π0 = πv := by
  funext i
  unfold π0 equalSplitPayment
  rw [I0_app]
  fin_cases i
  · have : pre ∩ A 0 = {2, 3} := by decide
    simp only [Fin.zero_eta, Fin.isValue]; rw [this, Finset.sum_pair (by decide), supp_2, supp_3]
    simp [I0_cost, c, πv]; norm_num
  · have : pre ∩ A 1 = ∅ := by decide
    simp only [Fin.mk_one, Fin.isValue]; rw [this]; simp [πv]
  · have : pre ∩ A 2 = ∅ := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]; simp [πv]
  · have : pre ∩ A 3 = {2} := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this, Finset.sum_singleton, supp_2]
    simp [I0_cost, c, πv]; norm_num
  · have : pre ∩ A 4 = {2} := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this, Finset.sum_singleton, supp_2]
    simp [I0_cost, c, πv]; norm_num
  · have : pre ∩ A 5 = {5} := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this, Finset.sum_singleton, supp_5]
    simp [I0_cost, c, πv]; norm_num
  · have : pre ∩ A 6 = {5} := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this, Finset.sum_singleton, supp_5]
    simp [I0_cost, c, πv]; norm_num
  · have : pre ∩ A 7 = {5} := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this, Finset.sum_singleton, supp_5]
    simp [I0_cost, c, πv]; norm_num
  · have : pre ∩ A 8 = ∅ := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]; simp [πv]

noncomputable def αA : ℝ := (27 / 2 - costSet I0 pre) / I0.budget

theorem water : IsRebalanced I0 αA π0 b0 ∧ IsMinimumEndowment π0 b0 (3 / 2) := by
  apply rebalancing_water_filling_is_optimal I0 αA π0 b0 (3 / 2)
  · intro i; rw [π0_val]; fin_cases i <;> simp [b0, πv, max_def] <;> norm_num
  · rw [αA, costSet_pre, I0_budget]; simp [b0, Fin.sum_univ_succ]; norm_num
  · exact ⟨1, by rw [π0_val]; simp [πv]; norm_num⟩

theorem profile : IsPreallocationProfile I0 pre αA π0 b0 := by
  refine ⟨by rw [αA, costSet_pre, I0_budget]; norm_num, ⟨fun i => ?_, ?_⟩, water.1⟩
  · rw [π0_val]; fin_cases i <;> simp [πv] <;> norm_num
  · rw [π0_val, costSet_pre]; simp [πv, Fin.sum_univ_succ]; norm_num

theorem minshare : IsMinimumVoterBudgetShare I0 π0 b0 1 :=
  ⟨3 / 2, water.2, by rw [I0_budget]; norm_num⟩

/-! ### MES: buys `E` at rate `11/25`, strictly below the rate `99/200` of `p₁, p₂`. -/

noncomputable def r1 : Fin 9 → ℝ := ![1 / 100, 2 / 5, 2 / 5, 1, 1, 0, 3 / 10, 3 / 10, 3 / 2]

theorem b0_0 : b0 0 = 1 / 100 := rfl
theorem b0_1 : b0 1 = 3 / 2 := rfl
theorem b0_2 : b0 2 = 3 / 2 := rfl
theorem b0_5 : b0 5 = 3 / 10 := rfl
theorem r1_0 : r1 0 = 1 / 100 := rfl
theorem r1_1 : r1 1 = 2 / 5 := rfl
theorem r1_2 : r1 2 = 2 / 5 := rfl
theorem c_4 : I0.cost 4 = 5 / 2 := rfl

noncomputable def s0 : MESState 9 (Fin 6) := ⟨pre, b0⟩
noncomputable def s1 : MESState 9 (Fin 6) := ⟨fin4, r1⟩

theorem rate_p (q : Fin 6) (hq : q = 0 ∨ q = 1) (σ : ℝ) (h : MESRate I0 I0.cost s0 q σ) :
    99 / 200 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  by_contra hlt; push Not at hlt
  have hcq : I0.cost q = 1 := by rcases hq with rfl | rfl <;> rfl
  have hs : supporters I0 q = {0, 1, 2} := by rcases hq with rfl | rfl; exact supp_0; exact supp_1
  rw [hs, hcq] at hsum
  simp only [s0] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), b0_0, b0_1, b0_2] at hsum
  have h1 := min_le_left (1 / 100 : ℝ) (σ * 1)
  have h2 := min_le_right (3 / 2 : ℝ) (σ * 1)
  linarith

theorem rate_E_ge (σ : ℝ) (h : MESRate I0 I0.cost s0 4 σ) : 11 / 25 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  by_contra hlt; push Not at hlt
  rw [supp_4] at hsum
  simp only [s0] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), b0_1, b0_2, b0_5, c_4] at hsum
  have h1 := min_le_right (3 / 2 : ℝ) (σ * (5 / 2))
  have h2 := min_le_left (3 / 10 : ℝ) (σ * (5 / 2))
  linarith

theorem rate_E : MESRate I0 I0.cost s0 4 (11 / 25) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_4]
  simp only [s0]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), b0_1, b0_2, b0_5, c_4]
  rw [min_eq_right (by norm_num : (11 / 25 : ℝ) * (5 / 2) ≤ 3 / 2),
    min_eq_left (by norm_num : (3 / 10 : ℝ) ≤ 11 / 25 * (5 / 2))]
  norm_num

theorem select1 : MESSelects I0 I0.cost s0 4 (11 / 25) := by
  refine ⟨⟨by decide, ?_⟩, ⟨rate_E, fun σ hσ => rate_E_ge σ hσ⟩, ?_⟩
  · unfold SupporterFunds; rw [supp_4]; simp only [s0]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), b0_1, b0_2, b0_5, c_4]
    norm_num
  · intro q σ hq hσ
    have hq1 := hq.1
    simp only [s0] at hq1
    fin_cases q
    · linarith [rate_p 0 (Or.inl rfl) σ hσ.1]
    · linarith [rate_p 1 (Or.inr rfl) σ hσ.1]
    · exact absurd (by decide) hq1
    · exact absurd (by decide) hq1
    · exact rate_E_ge σ hσ.1
    · exact absurd (by decide) hq1

theorem next1 : s1 = mesNext I0 I0.cost s0 4 (11 / 25) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨by decide, ?_⟩
  funext i
  rw [supp_4]
  fin_cases i <;> simp [r1, b0, I0_cost, c] <;> norm_num

theorem terminal : MESTerminal I0 s1 := by
  intro p hp
  have hp' : p = 0 ∨ p = 1 := by
    simp only [s1, fin4] at hp
    fin_cases p <;> simp_all
  unfold SupporterFunds
  have hs : supporters I0 p = {0, 1, 2} := by rcases hp' with rfl | rfl; exact supp_0; exact supp_1
  have hcp : I0.cost p = 1 := by rcases hp' with rfl | rfl <;> rfl
  rw [hs, hcp]
  simp only [s1]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), r1_0, r1_1, r1_2]
  norm_num

theorem mes : IsCostMESOutcome I0 pre b0 fin4 :=
  ⟨s1, MESRun.step s0 s1 s1 4 (11 / 25) select1 next1 (MESRun.refl _), terminal, rfl⟩

/-! ### The three-voter violation. -/

theorem violation (i : Fin 9) (hi : i ∈ ({0, 1, 2} : Finset (Fin 9))) :
    ¬ ((1 : ℝ) * (({0, 1, 2} : Finset (Fin 9)).card : ℝ) * I0.budget / (9 : ℕ) <
      costSatisfaction I0 i fin4 + costSet I0 {0, 1}) := by
  have hQc : costSet I0 {0, 1} = 2 := by
    rw [costSet, Finset.sum_pair (by decide)]; simp [I0_cost, c]; norm_num
  have hc : ({0, 1, 2} : Finset (Fin 9)).card = 3 := by decide
  rw [hQc, hc, I0_budget]
  unfold costSatisfaction
  rw [I0_app]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have : fin4 ∩ A 0 = {2, 3} := by decide
    rw [this, costSet, Finset.sum_pair (by decide)]; simp [I0_cost, c]; norm_num
  · have : fin4 ∩ A 1 = {4} := by decide
    rw [this]; simp [costSet, I0_cost, c]; norm_num
  · have : fin4 ∩ A 2 = {4} := by decide
    rw [this]; simp [costSet, I0_cost, c]; norm_num

theorem hQ : ({0, 1} : Finset (Fin 6)) ⊆ commonApproved I0 {0, 1, 2} \ fin4 := by
  rw [commonApproved, I0_app]; decide

end T33

end MixedPB

open MixedPB in
theorem solution :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ 3)
      (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = 2),
      ∃ i ∈ N', αE * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + costSet I Q) := by
  intro h
  obtain ⟨i, hi, hlt⟩ := h T33.I0 .standard (1219 / 200) (by norm_num) T33.pre T33.fin4 T33.αA 1
    T33.π0 T33.b0 T33.greedy rfl T33.profile T33.minshare T33.mes {0, 1, 2} ⟨0, by simp⟩
    (by decide) {0, 1} T33.hQ (by decide)
  exact T33.violation i hi hlt
