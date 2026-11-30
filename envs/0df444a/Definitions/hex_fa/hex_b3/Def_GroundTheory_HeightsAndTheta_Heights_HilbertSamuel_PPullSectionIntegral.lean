-- Prove2me | Definitions.hex_fa.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullSectionIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullSectionIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:24.01824+00:00
-- url     : https://prove2.me/theorems/fab34d43-2f37-40a2-beff-63477c033c3a
-- title:
--   PPull Section Integral
-- statement:
--   Definitions and structural lemmas for PPull Section Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegral.lean

import Mathlib
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
namespace PullSectionIntegral
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end PullSectionIntegral
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


