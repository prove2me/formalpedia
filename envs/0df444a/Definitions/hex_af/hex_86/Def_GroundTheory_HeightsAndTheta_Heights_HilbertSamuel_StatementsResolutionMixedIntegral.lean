-- Prove2me | Definitions.hex_af.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMixedIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMixedIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:52:02.343003+00:00
-- url     : https://prove2.me/theorems/af869086-d772-5581-9191-f8f5f29add0c
-- title:
--   Statements Resolution Mixed Integral
-- statement:
--   Definitions and structural lemmas for Statements Resolution Mixed Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionMixedIntegral.lean

import Mathlib
import Definitions.hex_68.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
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
def ResolutionMixedIntegral.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ)
    (m₁ : ConeMetric ℂ (Ix κ)), IsSmoothMetric m₁ →
    ∑ i ∈ Finset.range (D + 1),
        ptsIntegral (ι := GlobalTheory κ) (coordIdeal ℤ d.x) (mixPot d.m m₁ D i) (logRatio d.m m₁) =
      ((D : ℝ) + 1) * resMetricInt d m₁
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


