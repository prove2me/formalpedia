-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.volume_ball_gLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:27:44.514745+00:00
-- url     : https://prove2.me/submissions/fce42606-a54d-435c-a489-b0641737222e

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (ρ : ℝ) :
    volume (Metric.ball (0 : gLie ε) ρ) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (dimL ε))) ρ) := by
  have hmp := ((obG ε).repr).measurePreserving
  have h := hmp.measure_preimage (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (dimL ε)))) (ε := ρ)).nullMeasurableSet
  rw [LinearIsometryEquiv.preimage_ball, map_zero] at h
  exact h
end Formalism.MainNotions.S.Gauge
