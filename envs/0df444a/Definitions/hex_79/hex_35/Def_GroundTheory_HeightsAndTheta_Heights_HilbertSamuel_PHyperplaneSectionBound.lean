-- Prove2me | Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:25:17.303973+00:00
-- url     : https://prove2.me/theorems/79350c27-f1ac-5d03-b04a-3faf4ffe4828
-- title:
--   PHyperplane Section Bound
-- statement:
--   Definitions and structural lemmas for PHyperplane Section Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneSectionBound.lean

import Mathlib
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneSectionBound
import Definitions.hex_35.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneQuotientBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
section Mul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
end Mul
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


