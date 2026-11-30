-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cpt_abs_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:06:24.402134+00:00
-- url     : https://prove2.me/submissions/430d24b2-1231-48fa-8db2-4f6aa327216e

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {c a B : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : |a| ≤ B) :
    |max (c * a) 0| ≤ B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg a) h
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ hB
  calc c * a ≤ |c * a| := le_abs_self _
    _ = c * |a| := by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg a)
    _ ≤ B := by rw [one_mul]; exact h
end GlobalTheory.CompanionTheory.Ar.Giv
