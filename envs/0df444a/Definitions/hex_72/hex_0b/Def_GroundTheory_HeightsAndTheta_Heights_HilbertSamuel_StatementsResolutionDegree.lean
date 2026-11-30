-- Prove2me | Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:41.224646+00:00
-- url     : https://prove2.me/theorems/720b5397-48d6-535a-a304-9ae3face6970
-- title:
--   Statements Resolution Degree
-- statement:
--   Definitions and structural lemmas for Statements Resolution Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionDegree.lean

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
def ResolutionDegree.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ)
    (e : Fin (D + 1) → Ix κ) (m : ConeMetric ℂ (Ix κ)), IsProjFrame d.x e → IsSmoothMetric m →
    mInt d.R.A (fun _ => resPot d m) (fun _ => 1) = (projDeg d.x e : ℝ)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


