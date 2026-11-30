-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.resc_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:03:18.86692+00:00
-- url     : https://prove2.me/submissions/67893df1-71ab-488d-9aea-ec92e200dc09

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Theorems.hex_c4.hex_53.Thm_Formalism_MainNotions_DIV_Inh_resc_dist
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
variable (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) (hs : 0 < s)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution [CompleteSpace K] : CompleteSpace (WithAbs (rescAbs K s hs)) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have hc : CauchySeq (fun n => (u n).ofAbs) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε ^ s) (Real.rpow_pos_of_pos hε s)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [resc_dist] at this
    rw [dist_eq_norm]
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hs).1 this
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨WithAbs.toAbs _ a, ?_⟩
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε ^ (1 / s)) (Real.rpow_pos_of_pos hε _)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [dist_eq_norm] at this
  rw [resc_dist]
  have h2 := Real.rpow_lt_rpow (norm_nonneg _) this hs
  rwa [← Real.rpow_mul hε.le, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one] at h2
end Formalism.MainNotions.DIV.Inh
