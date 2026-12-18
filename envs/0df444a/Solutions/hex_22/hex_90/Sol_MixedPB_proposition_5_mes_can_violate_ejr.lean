-- Prove2me | solution 1 for MixedPB.proposition_5_mes_can_violate_ejr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:50:22.966116+00:00
-- url     : https://prove2.me/submissions/53f43b0a-a281-4294-b0ab-670e7abb701e

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

namespace MSProp5

/-- Projects: `0 = y` (cost 3/10, voters 0,2,3) and `1 = T` (cost 2, voters 0,1). -/
def A5 : Fin 4 → Finset (Fin 2) := ![{0, 1}, {1}, {0}, {0}]
noncomputable def c5 : Fin 2 → ℝ := ![3 / 10, 2]

theorem c5_pos (j : Fin 2) : 0 < c5 j := by fin_cases j <;> simp [c5]

noncomputable def I5 : Instance 4 (Fin 2) where
  budget := 4
  approvals := A5
  cost := c5
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := c5_pos
  support_nonempty := by decide

theorem I5_app : I5.approvals = A5 := rfl
theorem I5_cost : I5.cost = c5 := rfl
theorem I5_budget : I5.budget = 4 := rfl

theorem supp0 : supporters I5 0 = {0, 2, 3} := by
  ext i; rw [supporters, Finset.mem_filter, I5_app]; fin_cases i <;> decide
theorem supp1 : supporters I5 1 = {0, 1} := by
  ext i; rw [supporters, Finset.mem_filter, I5_app]; fin_cases i <;> decide

noncomputable def b5 : Fin 4 → ℝ := fun _ => 1
noncomputable def r5 : Fin 4 → ℝ := ![9 / 10, 1, 9 / 10, 9 / 10]

/-- The pre-allocation profile is forced: `π = 0` and `b = (1,1,1,1)`. -/
theorem profile_forced (π b : Fin 4 → ℝ) (h : IsPreallocationProfile I5 ∅ 1 π b) : b = b5 := by
  obtain ⟨-, ⟨hπ, hπs⟩, ⟨hbp, L, hL, hopt⟩⟩ := h
  have hπ0 : ∀ i, π i = 0 := by
    have hs : ∑ i, π i = 0 := le_antisymm (by simpa [costSet] using hπs)
      (Finset.sum_nonneg fun i _ => hπ i)
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hπ j)).1 hs i (Finset.mem_univ _)
  have hconst : BudgetProfile I5 1 b5 := ⟨fun _ => zero_le_one, by simp [b5, I5_budget]⟩
  have hmin : IsMinimumEndowment π b5 1 :=
    ⟨fun i => by simp [b5, hπ0 i], ⟨0, by simp [b5, hπ0 0]⟩⟩
  have h1L := hopt _ _ hconst hmin
  have hge : ∀ i, 1 ≤ b i := fun i => by have := hL.1 i; rw [hπ0 i] at this; linarith
  have hsum := hbp.2
  rw [I5_budget, Fin.sum_univ_four] at hsum
  funext i
  simp only [b5]
  have h0 := hge 0; have h1 := hge 1; have h2 := hge 2; have h3 := hge 3
  fin_cases i <;> simp <;> linarith

noncomputable def s0 : MESState 4 (Fin 2) := ⟨∅, b5⟩
noncomputable def s1 : MESState 4 (Fin 2) := ⟨{0}, r5⟩

theorem fin2_cases (q : Fin 2) : q = 0 ∨ q = 1 := by fin_cases q <;> simp

theorem rate_ge (s : MESState 4 (Fin 2)) (q : Fin 2) (σ : ℝ)
    (h : MESRate I5 I5.cost s q σ) : 1 ≤ ((supporters I5 q).card : ℝ) * σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hle : ∑ i ∈ supporters I5 q, min (s.remaining i) (σ * I5.cost q) ≤
      ∑ _i ∈ supporters I5 q, σ * I5.cost q :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hc := I5.cost_pos q
  nlinarith

theorem select : MESSelects I5 I5.cost s0 0 (1 / 3) := by
  have hrate : MESRate I5 I5.cost s0 0 (1 / 3) := by
    refine ⟨by norm_num, ?_⟩
    rw [supp0, I5_cost]; simp [s0, b5, c5, Finset.sum_insert]; norm_num
  have hlow : ∀ q σ, MESRate I5 I5.cost s0 q σ → 1 / 3 ≤ σ := by
    intro q σ h
    have h1 := rate_ge s0 q σ h
    have hσ := h.1
    rcases fin2_cases q with rfl | rfl
    · rw [supp0] at h1; simp at h1; linarith
    · rw [supp1] at h1; simp at h1; linarith
  refine ⟨⟨by simp [s0], ?_⟩, ⟨hrate, fun σ hσ => hlow 0 σ hσ⟩, fun q σ _ hq => hlow q σ hq.1⟩
  unfold SupporterFunds; rw [supp0, I5_cost]; simp [s0, b5, c5, Finset.sum_insert]; norm_num

theorem next : s1 = mesNext I5 I5.cost s0 0 (1 / 3) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨by simp, ?_⟩
  funext i
  rw [supp0, I5_cost]
  fin_cases i <;> simp [r5, b5, c5] <;> norm_num

theorem terminal : MESTerminal I5 s1 := by
  intro p hp
  rcases fin2_cases p with rfl | rfl
  · simp [s1] at hp
  · unfold SupporterFunds; rw [supp1, I5_cost]; simp [s1, r5, c5, Finset.sum_insert]; norm_num

theorem mes : IsCostMESOutcome I5 ∅ b5 {0} :=
  ⟨s1, MESRun.step s0 s1 s1 0 (1 / 3) select next (MESRun.refl _), terminal, rfl⟩

theorem not_ejr : ¬ EJR I5 1 {0} := by
  intro h
  have hcoh : IsCohesive I5 1 {0, 1} {1} := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro x hx
      simp at hx; subst hx
      rw [commonApproved, Finset.mem_filter, I5_app]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi; simp at hi; rcases hi with rfl | rfl <;> decide
    · simp [costSet, I5_cost, c5, I5_budget] <;> norm_num
  rcases h _ _ hcoh with h1 | ⟨i, hi, hle⟩
  · have := h1 (Finset.mem_singleton_self 1); simp at this
  · simp at hi
    rcases hi with rfl | rfl
    · have : costSatisfaction I5 0 {0} = 3 / 10 := by
        simp [costSatisfaction, costSet, I5_app, A5, I5_cost, c5]
      rw [this] at hle
      simp [costSet, I5_cost, c5] at hle <;> norm_num at hle
    · have : costSatisfaction I5 1 {0} = 0 := by
        simp [costSatisfaction, costSet, I5_app, A5]
      rw [this] at hle
      simp [costSet, I5_cost, c5] at hle <;> norm_num at hle

end MSProp5

end MixedPB

open MixedPB in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (α : ℝ), 0 < α ∧ α ≤ 1 ∧
      ∀ π b : Fin n → ℝ, IsPreallocationProfile I ∅ α π b →
        ∃ Pstar : Finset (Fin m),
          IsCostMESOutcome I ∅ b Pstar ∧ ¬ EJR I α Pstar := by
  refine ⟨4, 2, MSProp5.I5, 1, by norm_num, le_rfl, fun π b h => ⟨{0}, ?_, MSProp5.not_ejr⟩⟩
  rw [MSProp5.profile_forced π b h]
  exact MSProp5.mes
