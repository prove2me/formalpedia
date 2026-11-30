-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_int_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:35.914509+00:00
-- url     : https://prove2.me/submissions/e1afa539-d5b3-41fa-b877-12dad72902ed

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Theorems.hex_b5.hex_84.Thm_Formalism_HermitianLatticeCounting_Final_S7_tauIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (f j n0 : ℕ) (hf : 1 ≤ f) (hj : 1 ≤ j) (hn : 1 ≤ n0) :
    Integrable ((Set.Ioo (0 : ℝ) (1 / 2)).indicator fun t : ℝ => t ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / t)) ∧
      ∫ t, (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun t : ℝ => t ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / t)) t =
        (1 / 2) ^ (2 * j * n0 * f) / (n0 : ℝ) := by
  have hT := Formalism.HermitianLatticeCounting.Final.S7.tauIntegral f j n0 hf hj hn
  have hpos : (0 : ℝ) < (1 / 2) ^ (2 * j * n0 * f) / (n0 : ℝ) := by positivity
  have hII : IntervalIntegrable (fun t : ℝ => t ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / t)) volume 0 (1 / 2) := by
    by_contra hcon
    rw [intervalIntegral.integral_undef hcon] at hT
    exact hpos.ne hT
  have hI : IntegrableOn (fun t : ℝ => t ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / t)) (Set.Ioc 0 (1 / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hII
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).2 (hI.mono_set Set.Ioo_subset_Ioc_self), ?_⟩
  rw [integral_indicator measurableSet_Ioo, ← hT, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
end Formalism.MainNotions.LeviCoordinates
