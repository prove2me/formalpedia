-- Prove2me | Definitions.hex_39.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionProduct
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionProduct
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:43:05.810516+00:00
-- url     : https://prove2.me/theorems/396a0907-b623-55e3-b822-ab540802e8c6
-- title:
--   PSection Product
-- statement:
--   Definitions and structural lemmas for PSection Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionProduct.lean

import Mathlib
import Definitions.hex_6b.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionProduct
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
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
namespace SectionProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end SectionProduct
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


