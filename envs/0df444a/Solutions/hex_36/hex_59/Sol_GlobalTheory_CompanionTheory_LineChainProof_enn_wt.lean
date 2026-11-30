-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.enn_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:00:52.415824+00:00
-- url     : https://prove2.me/submissions/ba3891dc-e499-4c69-85d9-14425d967326

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution (S : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * S * t)) = ENNReal.ofReal (wt S u t) := by
  unfold wt
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
end GlobalTheory.CompanionTheory.LineChainProof
