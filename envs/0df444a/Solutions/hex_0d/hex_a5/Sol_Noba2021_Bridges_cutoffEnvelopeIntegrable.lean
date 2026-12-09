-- Prove2me | solution 1 for Noba2021.Bridges.cutoffEnvelopeIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:06:13.469358+00:00
-- url     : https://prove2.me/submissions/5895202c-ed06-43b4-b3fe-af5be51cae0a

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_28.hex_7a.Thm_Noba2021_Bridges_exteriorAbsoluteMomentIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hν : IsLevyMeasure μ) (r C K : ℝ) (hr : 0 < r)
    (g : ℝ → ℝ) (hg : IntegrableOn g {z : ℝ | |z| < r} μ)
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    Integrable (fun z : ℝ => if |z| < r then C*g z else K*(1+|z|)) μ := by
  let S := {z : ℝ | |z| < r}
  have hm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have he : Sᶜ = {z : ℝ | r ≤ |z|} := by ext z; simp [S,not_lt]
  rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
  constructor
  · refine (hg.const_mul C).congr ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    exact (if_pos hz).symm
  · refine ((he.symm ▸ Noba2021.Bridges.exteriorAbsoluteMomentIntegrable μ hν r hr hbig).const_mul K).congr ?_
    filter_upwards [ae_restrict_mem hm.compl] with z hz
    exact (if_neg hz).symm
