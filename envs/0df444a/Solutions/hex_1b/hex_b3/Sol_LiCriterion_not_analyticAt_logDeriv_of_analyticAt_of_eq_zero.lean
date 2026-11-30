-- Prove2me | solution 1 for LiCriterion.not_analyticAt_logDeriv_of_analyticAt_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:37.295462+00:00
-- url     : https://prove2.me/submissions/714f6c00-2df3-4d25-9a2f-7fe987dfccea

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
import Theorems.hex_dc.hex_fb.Thm_LiCriterion_not_continuousAt_of_tendsto_norm_atTop
import Theorems.hex_f8.hex_26.Thm_LiCriterion_tendsto_norm_logDeriv_of_analyticAt_of_eq_zero

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution {f : ℂ → ℂ} {z0 : ℂ}
    (hf : AnalyticAt ℂ f z0) (hf0 : f z0 = 0) (hne : ¬ (∀ᶠ z in 𝓝 z0, f z = 0)) :
    ¬ AnalyticAt ℂ (_root_.logDeriv f) z0 := by
  intro han
  have hcont : ContinuousAt (_root_.logDeriv f) z0 := han.continuousAt
  have hunb := tendsto_norm_logDeriv_of_analyticAt_of_eq_zero (f := f) (z0 := z0) hf hf0 hne
  exact not_continuousAt_of_tendsto_norm_atTop (_root_.logDeriv f) z0 hunb hcont
end LiCriterion
