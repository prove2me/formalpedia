-- Prove2me | solution 1 for MetricTSPSublinear.mst_tsp_concave_metric
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:51:22.019449+00:00
-- url     : https://prove2.me/submissions/9875bfc3-9907-4987-b3cb-07811c9afd0d

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_8c.hex_78.Thm_MetricTSPSublinear_sum_metric_superadd
import Theorems.hex_52.hex_c2.Thm_MetricTSPSublinear_scale_homogeneous

open MetricTSPSublinear in
theorem solution {n : ℕ} (d₁ d₂ : Fin n → Fin n → ℝ) (hd₁ : DoublingMST.IsMetric d₁)
    (hd₂ : DoublingMST.IsMetric d₂) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * DoublingMST.mstWeight d₁ + b * DoublingMST.mstWeight d₂ ≤
      DoublingMST.mstWeight (fun u v => a * d₁ u v + b * d₂ u v) ∧
    a * MetricTSP.tspOpt d₁ + b * MetricTSP.tspOpt d₂ ≤
      MetricTSP.tspOpt (fun u v => a * d₁ u v + b * d₂ u v) := by
  have hscale : ∀ (c : Fin n → Fin n → ℝ) (t : ℝ), 0 < t → DoublingMST.IsMetric c →
      DoublingMST.IsMetric (fun u v => t * c u v) := by
    intro c t ht hc
    refine ⟨fun x y => ?_, fun x y => by simp only [hc.2.1 x y], fun x y z => ?_⟩
    · simp only [mul_eq_zero, ht.ne', false_or]; exact hc.1 x y
    · have := hc.2.2 x y z; simp only; nlinarith
  rcases ha.eq_or_lt with rfl | ha'
  · have e : (fun u v => 0 * d₁ u v + b * d₂ u v) = (fun u v => b * d₂ u v) := by
      funext u v; ring
    rw [e, (scale_homogeneous d₂ b hb Finset.univ).1, (scale_homogeneous d₂ b hb Finset.univ).2.2]
    constructor <;> linarith
  rcases hb.eq_or_lt with rfl | hb'
  · have e : (fun u v => a * d₁ u v + 0 * d₂ u v) = (fun u v => a * d₁ u v) := by
      funext u v; ring
    rw [e, (scale_homogeneous d₁ a ha Finset.univ).1, (scale_homogeneous d₁ a ha Finset.univ).2.2]
    constructor <;> linarith
  have h := sum_metric_superadd (fun u v => a * d₁ u v) (fun u v => b * d₂ u v)
    (hscale d₁ a ha' hd₁) (hscale d₂ b hb' hd₂) Finset.univ
  rw [(scale_homogeneous d₁ a ha Finset.univ).1, (scale_homogeneous d₂ b hb Finset.univ).1,
    (scale_homogeneous d₁ a ha Finset.univ).2.2, (scale_homogeneous d₂ b hb Finset.univ).2.2] at h
  exact ⟨h.1, h.2.2⟩
