-- Prove2me | solution 1 for SharedControl.ts_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:51:20.894161+00:00
-- url     : https://prove2.me/submissions/5430a7b7-44c5-4797-b85b-5d0fc7628f12

import Mathlib
import Definitions.hex_8a.hex_df.Def_SharedControl_Model
import Definitions.hex_b6.hex_27.Def_SharedControl_Standing
import Definitions.hex_f9.hex_3d.Def_SharedControl_Feasible
import Definitions.hex_a3.hex_41.Def_SharedControl_ts
import Definitions.hex_cc.hex_18.Def_SharedControl_rbar
import Theorems.hex_e0.hex_c6.Thm_SharedControl_ts_isLeast
import Theorems.hex_b4.hex_61.Thm_SharedControl_approval_prob_eq_one_iff

open MeasureTheory ProbabilityTheory SharedControl

private lemma integrable_r {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    Integrable M.r M.P := by
  have := hM.isProbabilityMeasure
  refine Integrable.of_bound hM.measurable_r.aestronglyMeasurable M.rh ?_
  filter_upwards [hM.ae_mem_Icc] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hM.rl_nonneg hω.1)]
  exact hω.2

private lemma cond_eq_self_of_le {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M)
    {t : ℝ} (ht : t ≤ M.πg + M.rl) :
    M.P[|{ω | t ≤ M.πg + M.r ω}] = M.P := by
  have := hM.isProbabilityMeasure
  have h1 : M.P {ω | t ≤ M.πg + M.r ω} = 1 :=
    (approval_prob_eq_one_iff M hM t).mpr ht
  have hae : ∀ᵐ ω ∂M.P, ω ∈ {ω | t ≤ M.πg + M.r ω} := by
    filter_upwards [hM.ae_mem_Icc] with ω hω
    linarith [hω.1]
  rw [ProbabilityTheory.cond, h1, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem hae]

private lemma integral_payoff_eq {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M)
    (t : ℝ) :
    ∫ ω, (M.πg - M.r ω + t) ∂M.P = M.πg - rbar M + t := by
  have := hM.isProbabilityMeasure
  have hr : Integrable M.r M.P := integrable_r M hM
  have hsub : Integrable (fun ω => M.πg - M.r ω) M.P := (integrable_const M.πg).sub hr
  rw [integral_add hsub (integrable_const t), integral_sub (integrable_const M.πg) hr,
    integral_const, integral_const]
  simp [rbar]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    ts M ≤ M.πg + M.rl ↔ rbar M - M.rl ≤ 2 * M.πg := by
  have hleast := (ts_isLeast M hM).1
  constructor
  · intro hts_le
    have hfeas : Feasible M (ts M) := hleast.1
    have hcond : M.P[|{ω | ts M ≤ M.πg + M.r ω}] = M.P := cond_eq_self_of_le M hM hts_le
    have hint : 0 ≤ M.πg - rbar M + ts M := by
      have h := hfeas.2.2
      rw [hcond, integral_payoff_eq M hM (ts M)] at h
      exact h
    linarith
  · intro hparam
    have ht_nonneg : 0 ≤ M.πg + M.rl := by linarith [hM.πg_pos, hM.rl_nonneg]
    have ht_prob : M.P {ω | M.πg + M.rl ≤ M.πg + M.r ω} = 1 :=
      (approval_prob_eq_one_iff M hM (M.πg + M.rl)).mpr le_rfl
    have ht_pos : 0 < M.P {ω | M.πg + M.rl ≤ M.πg + M.r ω} := by
      rw [ht_prob]
      exact zero_lt_one
    have hcond : M.P[|{ω | M.πg + M.rl ≤ M.πg + M.r ω}] = M.P :=
      cond_eq_self_of_le M hM le_rfl
    have ht_int : 0 ≤ ∫ ω, (M.πg - M.r ω + (M.πg + M.rl))
        ∂(M.P[|{ω | M.πg + M.rl ≤ M.πg + M.r ω}]) := by
      rw [hcond, integral_payoff_eq M hM (M.πg + M.rl)]
      linarith
    exact hleast.2 ⟨ht_nonneg, ht_pos, ht_int⟩
