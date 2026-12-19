-- Prove2me | solution 1 for MixedPB.mes_not_budget_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:22:56.462628+00:00
-- url     : https://prove2.me/submissions/12de22e9-ee51-43cb-af83-3a3d232a25f8

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace MESNotMono

/-- Project `y = 0` (cost 3) approved by all three voters; project `x = 1` (cost 1/2)
approved by voter 0 only. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0, 1}, {0}, {0}]
  cost := ![3, 1 / 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = Finset.univ := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide
lemma c0 : inst.cost 0 = 3 := rfl
lemma c1 : inst.cost 1 = 1 / 2 := rfl

/-- Any MES rate of `x` from a state where voter 0 holds `r` is at least `1`. -/
lemma rate1_ge (s : MESState 3 (Fin 2)) (σ : ℝ) (h : MESRate inst inst.cost s 1 σ) : 1 ≤ σ := by
  obtain ⟨_, hs⟩ := h
  rw [sup1, Finset.sum_singleton, c1] at hs
  have := min_le_right (s.remaining 0) (σ * (1 / 2))
  linarith

/-- Small budgets `3/5`. -/
noncomputable def sA : MESState 3 (Fin 2) := ⟨∅, fun _ => 3 / 5⟩

lemma y_not_purch_A : ¬ MESPurchasable inst sA 0 := by
  rintro ⟨_, h⟩
  rw [SupporterFunds, sup0, c0] at h
  simp [sA] at h; norm_num at h

lemma x_purch_A : MESPurchasable inst sA 1 := by
  refine ⟨by simp [sA], ?_⟩
  rw [SupporterFunds, sup1, Finset.sum_singleton, c1]; simp [sA]; norm_num

lemma x_least_A : IsLeastMESRate inst inst.cost sA 1 1 := by
  refine ⟨⟨by norm_num, ?_⟩, fun σ h => rate1_ge sA σ h⟩
  rw [sup1, Finset.sum_singleton, c1]; simp [sA]; norm_num

lemma sel_A : MESSelects inst inst.cost sA 1 1 := by
  refine ⟨x_purch_A, x_least_A, fun q σ hq hσ => ?_⟩
  fin_cases q
  · exact absurd hq y_not_purch_A
  · exact rate1_ge sA σ hσ.1

lemma term_A : MESTerminal inst (mesNext inst inst.cost sA 1 1) := by
  intro p hp
  fin_cases p
  · show SupporterFunds inst _ 0 < inst.cost 0
    rw [SupporterFunds, sup0, c0]
    simp [mesNext, sA, Fin.sum_univ_three, sup1, c1]; norm_num
  · simp [mesNext] at hp

/-- Larger budgets `6/5`. -/
noncomputable def sB : MESState 3 (Fin 2) := ⟨∅, fun _ => 6 / 5⟩

lemma y_rate_B : MESRate inst inst.cost sB 0 (1 / 3) := by
  refine ⟨by norm_num, ?_⟩
  rw [sup0, c0]; simp [sB]; norm_num

lemma y_rate_eq (σ : ℝ) (h : MESRate inst inst.cost sB 0 σ) : min (6 / 5 : ℝ) (σ * 3) = 1 := by
  obtain ⟨_, hs⟩ := h
  rw [sup0, c0] at hs; simp [sB] at hs; linarith

lemma y_rate_ge (σ : ℝ) (h : MESRate inst inst.cost sB 0 σ) : 1 / 3 ≤ σ := by
  have := y_rate_eq σ h
  have := min_le_right (6 / 5 : ℝ) (σ * 3)
  linarith

lemma y_purch_B : MESPurchasable inst sB 0 := by
  refine ⟨by simp [sB], ?_⟩
  rw [SupporterFunds, sup0, c0]; simp [sB]; norm_num

lemma sel_B : MESSelects inst inst.cost sB 0 (1 / 3) := by
  refine ⟨y_purch_B, ⟨y_rate_B, fun σ h => y_rate_ge σ h⟩, fun q σ _ hσ => ?_⟩
  fin_cases q
  · exact y_rate_ge σ hσ.1
  · have := rate1_ge sB σ hσ.1; linarith

lemma term_B : MESTerminal inst (mesNext inst inst.cost sB 0 (1 / 3)) := by
  intro p hp
  fin_cases p
  · simp [mesNext] at hp
  · show SupporterFunds inst _ 1 < inst.cost 1
    rw [SupporterFunds, sup1, Finset.sum_singleton, c1]
    simp [mesNext, sB, sup0, c0]; norm_num

lemma run_B {s : MESState 3 (Fin 2)} (h : MESRun inst inst.cost sB s) (ht : MESTerminal inst s) :
    s.chosen = {0} := by
  cases h with
  | refl =>
    exfalso
    have := ht 0 (by simp [sB])
    have h2 := y_purch_B.2
    linarith
  | step _ t _ p ρ hsel htq hrest =>
    have hp : p = 0 := by
      by_contra hne
      have hp1 : p = 1 := by fin_cases p <;> simp_all
      subst hp1
      have h1 := rate1_ge sB ρ hsel.2.1.1
      have h2 := hsel.2.2 0 (1 / 3) y_purch_B ⟨y_rate_B, fun σ h => y_rate_ge σ h⟩
      linarith
    subst hp
    have hmin := y_rate_eq ρ hsel.2.1.1
    have hrem0 : t.remaining 0 = 1 / 5 := by
      subst htq; simp [mesNext, sup0, sB, c0]; rw [hmin]; norm_num
    have hch : t.chosen = {0} := by subst htq; simp [mesNext, sB]
    cases hrest with
    | refl => exact hch
    | step _ _ _ q σ hsel' =>
      exfalso
      have hq : q = 1 := by
        have := hsel'.1.1; rw [hch] at this; fin_cases q <;> simp_all
      subst hq
      have := hsel'.1.2
      rw [SupporterFunds, sup1, Finset.sum_singleton, hrem0, c1] at this
      norm_num at this

end MESNotMono
end MixedPB

open MixedPB MixedPB.MESNotMono in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)) (b₁ b₂ : ℝ) (T : Finset (Fin 2)),
    0 < b₁ ∧ b₁ ≤ b₂ ∧ IsCostMESOutcome I ∅ (fun _ => b₁) T ∧
      (∃ U, IsCostMESOutcome I ∅ (fun _ => b₂) U) ∧
      ∀ U, IsCostMESOutcome I ∅ (fun _ => b₂) U → ¬ T ⊆ U := by
  refine ⟨3, inst, 3 / 5, 6 / 5, {1}, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨_, MESRun.step sA _ _ 1 1 sel_A rfl (MESRun.refl _), term_A, ?_⟩
    simp [mesNext, sA]
  · exact ⟨_, _, MESRun.step sB _ _ 0 (1 / 3) sel_B rfl (MESRun.refl _), term_B, rfl⟩
  · rintro U ⟨s, hrun, hterm, rfl⟩
    rw [run_B hrun hterm]; decide
