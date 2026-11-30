-- Prove2me | Definitions.hex_b8.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionInterpIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionInterpIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:52:42.736055+00:00
-- url     : https://prove2.me/theorems/b8b52844-c717-4fe1-9aec-535551681433
-- title:
--   Statements Resolution Interp Integral
-- statement:
--   Definitions and structural lemmas for Statements Resolution Interp Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionInterpIntegral.lean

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
def ResolutionInterpIntegral.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ)
    (m₁ : ConeMetric ℂ (Ix κ)), IsSmoothMetric m₁ →
    ((D : ℝ) + 1) * resMetricInt d m₁ =
      ∑ i ∈ Finset.range (D + 1),
        mInt d.R.A (fun j : Fin D => if j.val < i then resPot d m₁ else resPot d d.m)
          (fun y => logRatio d.m m₁ (resPt d y))
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


