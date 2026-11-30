-- Prove2me | Definitions.hex_02.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMixedBridge
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMixedBridge
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:52:35.211052+00:00
-- url     : https://prove2.me/theorems/02197d10-b2c7-4c97-88e1-c417b98531a5
-- title:
--   Statements Resolution Mixed Bridge
-- statement:
--   Definitions and structural lemmas for Statements Resolution Mixed Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionMixedBridge.lean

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
noncomputable section
def ResolutionMixedBridge.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ)
    (M : Fin D → ConeMetric ℂ (Ix κ)) (m₁ : ConeMetric ℂ (Ix κ)),
    (∀ j, IsSmoothMetric (M j)) → IsSmoothMetric m₁ →
    ptsIntegral (ι := GlobalTheory κ) (coordIdeal ℤ d.x) (fun j z => Real.log ((M j).ρ z)) (logRatio d.m m₁) =
      mInt d.R.A (fun j => resPot d (M j)) (fun y => logRatio d.m m₁ (resPt d y))
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


