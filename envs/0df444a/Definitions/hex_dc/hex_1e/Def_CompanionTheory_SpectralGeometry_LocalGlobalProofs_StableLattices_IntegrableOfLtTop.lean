-- Prove2me | Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:57:32.155139+00:00
-- url     : https://prove2.me/theorems/dc1e0d2e-62c1-5f33-b866-2a7abdcbf5f9
-- title:
--   Integrable Of Lt Top
-- statement:
--   Definitions and structural lemmas for Integrable Of Lt Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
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
namespace GlobalTheory.CompanionTheory.LineChainProof
def wt (R : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℝ := ‖u t‖ ^ 2 * Real.exp (2 * R * t)
def src (R : ℝ) (u g : ℝ → ℂ) (t : ℝ) : ℝ :=
  2 * Real.exp (2 * R * t) * (g t * (starRingEnd ℂ) (u t)).re
section Energy
variable {u g : ℝ → ℂ} {z : ℂ} {R a : ℝ}
end Energy
end GlobalTheory.CompanionTheory.LineChainProof


