-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.wt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:23.289923+00:00
-- url     : https://prove2.me/submissions/3e99514e-f07e-480e-9bca-417882c76b17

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
theorem _root_.solution (R : ℝ) (u : ℝ → ℂ) (t : ℝ) : 0 ≤ wt R u t := by
  unfold wt; positivity
end GlobalTheory.CompanionTheory.LineChainProof
