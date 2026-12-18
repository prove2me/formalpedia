-- Prove2me | solution 1 for RiskBasedADL.waterfilling_optimal_monotone_risk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:16:12.300116+00:00
-- url     : https://prove2.me/submissions/ae882348-9789-423e-88da-9902960f3062

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Theorems.hex_8c.hex_f0.Thm_RiskBasedADL_waterfilling_pointwise_optimal

open MeasureTheory

namespace RBADL_CVAR

open RiskBasedADL

variable {n : ℕ} (M : RiskBasedADL.SingleAssetModel n)

theorem tstar_mem (h21 : M.Assumption21) (h22 : M.Assumption22) (t : ℝ) (hG : M.G t = M.Q) :
    t ∈ Set.Ioo 0 M.maxLev0 := by
  have hpτ := M.pτ_pos
  constructor
  · by_contra h
    push Not at h
    have : ∑ i, M.q i ≤ M.G t := by
      unfold SingleAssetModel.G SingleAssetModel.yCap
      apply Finset.sum_le_sum
      intro i _
      have hE := h22 i
      have : M.E i / M.pτ * t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hE.le hpτ.le) h
      exact le_max_of_le_left (by linarith)
    unfold SingleAssetModel.Assumption21 at h21
    linarith
  · by_contra h
    push Not at h
    have hn : Nonempty (Fin n) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      unfold SingleAssetModel.Assumption21 at h21
      simp at h21
      linarith [M.Q_pos]
    have : M.G t = 0 := by
      unfold SingleAssetModel.G SingleAssetModel.yCap
      apply Finset.sum_eq_zero
      intro i _
      have hE := h22 i
      have hle : M.lev i 0 ≤ t := le_trans (le_ciSup (f := fun j => M.lev j 0) (Set.finite_range _).bddAbove i) h
      unfold SingleAssetModel.lev at hle
      rw [sub_zero, div_le_iff₀ hE] at hle
      apply max_eq_right
      have : M.q i ≤ M.E i / M.pτ * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpτ]; linarith
      linarith
    rw [this] at hG
    linarith [M.Q_pos]

theorem yCap_feasible (t : ℝ) (hG : M.G t = M.Q) (ht : 0 ≤ t) (h22 : M.Assumption22) :
    M.yCap t ∈ M.feasible := by
  refine ⟨hG, fun i => ⟨le_max_right _ _, ?_⟩⟩
  unfold SingleAssetModel.yCap
  have : 0 ≤ M.E i / M.pτ * t := mul_nonneg (div_nonneg (h22 i).le M.pτ_pos.le) ht
  exact max_le (by linarith) (M.q_pos i).le

theorem loss_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)
    (hp : Integrable pT P) [IsFiniteMeasure P] (x : Fin n → ℝ) :
    Integrable (fun ω => M.loss x (pT ω)) P := by
  unfold SingleAssetModel.loss
  refine integrable_finsetSum _ (fun i _ => ?_)
  unfold SingleAssetModel.shortfall
  have : (fun ω => -(M.equity i (x i) (pT ω))) =
      fun ω => -(M.q i * M.pe i - x i * M.pτ + M.m i) + (M.q i - x i) * pT ω := by
    funext ω; unfold SingleAssetModel.equity; ring
  have h2 : Integrable (fun ω => -(M.equity i (x i) (pT ω))) P := by
    rw [this]; exact (integrable_const _).add (hp.const_mul _)
  exact h2.pos_part

end RBADL_CVAR

open RiskBasedADL in
theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (ρ : (Ω → ℝ) → EReal) (hρ : IsMonotoneRiskMeasure P ρ)
    (tstar : ℝ) (hG : M.G tstar = M.Q) :
    M.SolvesRisk ρ pT (M.yCap tstar) := by
  have ht := RBADL_CVAR.tstar_mem M h21 h22 tstar hG
  refine ⟨RBADL_CVAR.yCap_feasible M tstar hG ht.1.le h22, fun y hy => ?_⟩
  have hpw := waterfilling_pointwise_optimal M h21 h22 tstar ht hG y hy
  exact hρ _ _ (RBADL_CVAR.loss_integrable M P pT h23.2.1 _)
    (RBADL_CVAR.loss_integrable M P pT h23.2.1 _) (ae_of_all _ fun ω => hpw (pT ω))
