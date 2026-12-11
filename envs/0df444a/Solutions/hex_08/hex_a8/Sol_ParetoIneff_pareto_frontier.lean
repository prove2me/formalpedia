-- Prove2me | solution 1 for ParetoIneff.pareto_frontier
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:24:41.877054+00:00
-- url     : https://prove2.me/submissions/b1742ff6-4caf-4531-85d5-8d694420eb70

import Mathlib
import Definitions.hex_19.hex_18.Def_ParetoIneff_Mech_HasEquilibria
import Definitions.hex_65.hex_ad.Def_ParetoIneff_Mech_PoA
import Definitions.hex_2f.hex_42.Def_ParetoIneff_Mech_PoS
import Definitions.hex_9d.hex_2b.Def_ParetoIneff_Mech_TaskIndepAnon
import Definitions.hex_b9.hex_c2.Def_ParetoIneff_SP
import Theorems.hex_cf.hex_7b.Thm_ParetoIneff_theorem_6
import Theorems.hex_3d.hex_d3.Thm_ParetoIneff_theorem_7
import Theorems.hex_16.hex_f5.Thm_ParetoIneff_theorem_8
import Theorems.hex_be.hex_84.Thm_ParetoIneff_sp_in_class

open NNReal ENNReal ParetoIneff

theorem solution {n : ℕ} [NeZero n] :
    (∀ α : ℝ, 1 < α → ∀ M : Mech n, M.TaskIndepAnon → M.HasEquilibria →
      M.PoA < ENNReal.ofReal (((n : ℝ) - 1) * α + 1) →
        ENNReal.ofReal (((n : ℝ) - 1) / α + 1) ≤ M.PoS) ∧
    (2 ≤ n → ∀ α : ℝ, 1 < α → ∀ τ : TieRule n,
      (SP α τ).TaskIndepAnon ∧ (SP α τ).HasEquilibria ∧
        (SP α τ).PoA = ENNReal.ofReal (((n : ℝ) - 1) * α + 1) ∧
        (SP α τ).PoS = ENNReal.ofReal (((n : ℝ) - 1) / α + 1)) := by
  refine ⟨fun α hα M hTIA hM hPoA => ParetoIneff.theorem_6 α hα M hTIA hM hPoA, ?_⟩
  intro hn α hα τ
  have hClass := ParetoIneff.sp_in_class hn α hα τ
  have hPoA_le := ParetoIneff.theorem_7 hn α hα.le τ
  have hPoS_le := ParetoIneff.theorem_8 hn α hα.le τ hClass.2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hα_pos : (0 : ℝ) < α := by linarith
  have hPoA_eq : (SP α τ).PoA = ENNReal.ofReal (((n : ℝ) - 1) * α + 1) := by
    apply le_antisymm hPoA_le
    by_contra hnot
    have hlt : (SP α τ).PoA < ENNReal.ofReal (((n : ℝ) - 1) * α + 1) := lt_of_not_ge hnot
    have hne_top : (SP α τ).PoA ≠ ⊤ := ne_top_of_lt hlt
    let r : ℝ := ((SP α τ).PoA).toReal
    have hr_eq : ENNReal.ofReal r = (SP α τ).PoA := ENNReal.ofReal_toReal hne_top
    have hr_lt : r < ((n : ℝ) - 1) * α + 1 := by
      rw [← hr_eq] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mp hlt
    let α' : ℝ := max ((1 + α) / 2) ((r - 1 + ((n : ℝ) - 1) * α) / (2 * ((n : ℝ) - 1)))
    have hα'_gt1 : 1 < α' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hα'_lt : α' < α := by
      refine max_lt (by linarith) ?_
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hr_lt' : r < ((n : ℝ) - 1) * α' + 1 := by
      have hge : (r - 1 + ((n : ℝ) - 1) * α) / (2 * ((n : ℝ) - 1)) ≤ α' := le_max_right _ _
      have hmul : (r - 1 + ((n : ℝ) - 1) * α) / 2 ≤ ((n : ℝ) - 1) * α' := by
        have := mul_le_mul_of_nonneg_left hge hn1_pos.le
        have heq : ((n : ℝ) - 1) * ((r - 1 + ((n : ℝ) - 1) * α) / (2 * ((n : ℝ) - 1))) =
            (r - 1 + ((n : ℝ) - 1) * α) / 2 := by
          field_simp
        linarith
      linarith
    have hPoA_lt' : (SP α τ).PoA < ENNReal.ofReal (((n : ℝ) - 1) * α' + 1) := by
      rw [← hr_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr hr_lt'
    have hPoS_ge' := ParetoIneff.theorem_6 α' hα'_gt1 (SP α τ) hClass.1 hClass.2 hPoA_lt'
    have hle_real : ((n : ℝ) - 1) / α' + 1 ≤ ((n : ℝ) - 1) / α + 1 := by
      have hcomb := le_trans hPoS_ge' hPoS_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    have hgt_real : ((n : ℝ) - 1) / α < ((n : ℝ) - 1) / α' :=
      div_lt_div_of_pos_left hn1_pos (by linarith) hα'_lt
    linarith
  have hPoS_eq : (SP α τ).PoS = ENNReal.ofReal (((n : ℝ) - 1) / α + 1) := by
    apply le_antisymm hPoS_le
    by_contra hnot
    have hlt : (SP α τ).PoS < ENNReal.ofReal (((n : ℝ) - 1) / α + 1) := lt_of_not_ge hnot
    have hne_top : (SP α τ).PoS ≠ ⊤ := ne_top_of_lt hlt
    let s : ℝ := ((SP α τ).PoS).toReal
    have hs_eq : ENNReal.ofReal s = (SP α τ).PoS := ENNReal.ofReal_toReal hne_top
    have hs_lt : s < ((n : ℝ) - 1) / α + 1 := by
      rw [← hs_eq] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    have hex_α' : ∃ α' : ℝ, α < α' ∧ s < ((n : ℝ) - 1) / α' + 1 := by
      by_cases hs1 : s ≤ 1
      · refine ⟨α + 1, by linarith, ?_⟩
        have : 0 < ((n : ℝ) - 1) / (α + 1) := by positivity
        linarith
      · push Not at hs1
        have hs1_pos : 0 < s - 1 := by linarith
        have hlt_inv : α < ((n : ℝ) - 1) / (s - 1) := by
          rw [lt_div_iff₀ hs1_pos]
          have : s - 1 < ((n : ℝ) - 1) / α := by linarith
          rwa [lt_div_iff₀ hα_pos, mul_comm] at this
        refine ⟨(α + ((n : ℝ) - 1) / (s - 1)) / 2, by linarith, ?_⟩
        have hα'_lt : (α + ((n : ℝ) - 1) / (s - 1)) / 2 < ((n : ℝ) - 1) / (s - 1) := by linarith
        have hα'_pos : 0 < (α + ((n : ℝ) - 1) / (s - 1)) / 2 := by linarith
        have h1 : (s - 1) * ((α + ((n : ℝ) - 1) / (s - 1)) / 2) < (n : ℝ) - 1 := by
          have := (lt_div_iff₀ hs1_pos).mp hα'_lt
          linarith
        have h2 : s - 1 < ((n : ℝ) - 1) / ((α + ((n : ℝ) - 1) / (s - 1)) / 2) := by
          rwa [lt_div_iff₀ hα'_pos]
        linarith
    obtain ⟨α', hα'_gt, hs_lt'⟩ := hex_α'
    have hPoA_lt' : (SP α τ).PoA < ENNReal.ofReal (((n : ℝ) - 1) * α' + 1) := by
      rw [hPoA_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)
    have hPoS_ge' := ParetoIneff.theorem_6 α' (by linarith) (SP α τ) hClass.1 hClass.2 hPoA_lt'
    rw [← hs_eq] at hPoS_ge'
    have hle_real : ((n : ℝ) - 1) / α' + 1 ≤ s :=
      (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp hPoS_ge'
    linarith
  exact ⟨hClass.1, hClass.2, hPoA_eq, hPoS_eq⟩
