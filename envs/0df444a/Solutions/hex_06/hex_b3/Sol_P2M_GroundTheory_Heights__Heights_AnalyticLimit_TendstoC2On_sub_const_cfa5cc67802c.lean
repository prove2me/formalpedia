-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_sub_const_cfa5cc67802c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:34:39.218013+00:00
-- url     : https://prove2.me/submissions/26252405-4f0c-4735-ac7c-859fca21c4c6

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace TendstoC2On
theorem _root_.solution {G : ℝ → E → ℝ} {f : E → ℝ} {K : Set E} {a : ℝ → ℝ}
    (h : TendstoC2On G f K) (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    TendstoC2On (fun t y => G t y - a t) f K := by
  have hd : ∀ t y, fderiv ℝ (fun y => G t y - a t) y = fderiv ℝ (G t) y :=
    fun t y => fderiv_sub_const (a t)
  have hd' : ∀ t, fderiv ℝ (fun y => G t y - a t) = fderiv ℝ (G t) := fun t => funext (hd t)
  refine ⟨Metric.tendstoUniformlyOn_iff.2 fun e he => ?_, by simpa only [hd'] using h.2.1,
    by simpa only [hd'] using h.2.2⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h.1 (e / 2) (by positivity),
    Metric.tendsto_nhds.1 ha (e / 2) (by positivity)] with t h1 h2 y hy
  have h3 := h1 y hy
  rw [Real.dist_eq] at h3 h2 ⊢
  rw [sub_zero] at h2
  have h4 := abs_add_le (f y - G t y) (a t)
  rw [show f y - (G t y - a t) = f y - G t y + a t by ring]
  linarith
end TendstoC2On
end GroundTheory.Heights₂.Heights.AnalyticLimit
