-- Prove2me | Definitions.hex_62.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMixedIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMixedIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:06.776778+00:00
-- url     : https://prove2.me/theorems/6202a5fc-7dbd-5949-b8ca-f5d637a2a708
-- title:
--   Statements Block Resolution Mixed Integral
-- statement:
--   Definitions and structural lemmas for Statements Block Resolution Mixed Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBlockResolutionMixedIntegral.lean

import Mathlib
import Definitions.hex_c2.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BlockResolutionMetricObjects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def BlockResolutionMixedIntegral.Statement : Prop :=
  ∀ (D : ℕ) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (d : HSMBlockDatum D K ι Ω) (A' : HermLine ι), A'.a = unitDeg d.k₀ → IsSmoothHerm A' →
    ∑ i ∈ Finset.range (D + 1),
        ptsIntegral (mCoordIdeal d.y) (blockMixPot d.A A' D i) (fun z => Real.log (A'.h z / d.A.h z)) =
      ((D : ℝ) + 1) * blockMetricInt d A'
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


