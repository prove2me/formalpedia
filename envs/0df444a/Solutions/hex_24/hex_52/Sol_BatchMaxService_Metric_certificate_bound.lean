-- Prove2me | solution 1 for BatchMaxService.Metric.certificate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:13.72649+00:00
-- url     : https://prove2.me/submissions/451c0ab5-8d45-43aa-8db5-c744ff93066b

import Theorems.hex_78.hex_50.Thm_BatchMaxService_Metric_normalized_schedule
import Theorems.hex_17.hex_4c.Thm_BatchMaxService_Metric_normalized_certificate_le

open BatchMaxService.Metric

theorem solution {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n)
    (gs : List CertificateGroup) (hw : ValidFamily I gs)
    (hcover : realGroupIds gs = I.ids) :
    (∀ σ : Schedule n, Feasible I σ →
      certificateSum gs ≤ delay I σ + 2 * movement σ ∧
      delay I σ + 2 * movement σ ≤ 2 * cost I σ) ∧
    ENNReal.ofReal (certificateSum gs) ≤ 2 * OPT I := by
  have hmov : ∀ σ : Schedule n, 0 ≤ movement σ := by
    intro σ
    unfold movement
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    unfold walkLength
    apply List.sum_nonneg
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨uv, -, rfl⟩ := hy
    exact dist_nonneg
  have hbd : ∀ e : ServiceEvent n, 0 ≤ batchDelay I e := by
    intro e
    unfold batchDelay
    have : ∀ (l : List ℝ) (a : ℝ), 0 ≤ a → 0 ≤ l.foldl max a := by
      intro l
      induction l with
      | nil => intro a ha; simpa using ha
      | cons x xs ih => intro a ha; exact ih _ (le_trans ha (le_max_left _ _))
    exact this _ 0 le_rfl
  have hdel : ∀ σ : Schedule n, 0 ≤ delay I σ := by
    intro σ
    unfold delay
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact hbd e
  have main : ∀ σ : Schedule n, Feasible I σ →
      certificateSum gs ≤ delay I σ + 2 * movement σ ∧
      delay I σ + 2 * movement σ ≤ 2 * cost I σ := by
    intro σ hσ
    obtain ⟨τ, hτ, hN, hm, hd⟩ := normalized_schedule I σ hσ
    have h1 := normalized_certificate_le I gs hw hcover τ hτ hN
    refine ⟨by linarith, ?_⟩
    unfold cost
    linarith [hdel σ]
  refine ⟨main, ?_⟩
  unfold OPT
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  apply le_iInf
  intro σ
  obtain ⟨h1, h2⟩ := main σ.1 σ.2
  have hc : 0 ≤ cost I σ.1 := by unfold cost; linarith [hmov σ.1, hdel σ.1]
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
