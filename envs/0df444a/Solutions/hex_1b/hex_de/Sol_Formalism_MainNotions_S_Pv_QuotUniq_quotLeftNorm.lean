-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.QuotUniq.quotLeftNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:43.230305+00:00
-- url     : https://prove2.me/submissions/4056ebf6-8d30-4479-b823-b3f5a7341f00

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_07.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuotientInvariantMeasurability_MeasurableAvgS
import Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
import Theorems.hex_a6.hex_7d.Thm_Formalism_MainNotions_S_Pv_QuotUniq_lintegral_eq_of_quot
import Theorems.hex_95.hex_6a.Thm_Formalism_MainNotions_S_Pv_QuotUniq_isQuotM_map_left
import Theorems.hex_54.hex_41.Thm_PI_QuotInvW_measurable_mm_right
import Theorems.hex_9e.hex_ff.Thm_quotient_measure_unitary_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.QuotUniq
open Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.QuotUniq
theorem _root_.solution : QuotLeftNorm := by
  intro k r z μG μS ν hz hT hG hS hq t ht hN hμS F hF hFS
  obtain ⟨h1, h2, h3, h4, h5⟩ := quotient_measure_unitary_group k r z hz hT
  have hset : PI.QuotientSetting (UH (Hpk k r)) (Sset k r z) μG μS ν :=
    ⟨h1, h2, h3, hG, hS, h4 μG hG, h5 μS hS, hq⟩
  have hq1 := isQuotM_map_left hset ht hμS
  have hL : Measurable (fun x : Mt k r => (fun i j => (t * Matrix.of x) i j : Mt k r)) :=
    PI.QuotInvW.measurable_mm_right (m := 2 * r + k + 1) t
  have e := lintegral_eq_of_quot ⟨h1, h2, h3, hG, hS, h4 μG hG, h5 μS hS, hq1⟩ hset hF
    (fun s hs x hx => hFS s hs x hx)
  rw [lintegral_map hF hL] at e
  exact e
end Formalism.MainNotions.S.Pv.QuotUniq
