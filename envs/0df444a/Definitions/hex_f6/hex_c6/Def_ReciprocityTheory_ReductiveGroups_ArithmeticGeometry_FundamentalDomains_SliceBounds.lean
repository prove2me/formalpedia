-- Prove2me | Definitions.hex_f6.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SliceBounds
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SliceBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:14:57.281168+00:00
-- url     : https://prove2.me/theorems/f6c65618-5cf3-5488-91b4-61c8f5edb026
-- title:
--   Slice Bounds
-- statement:
--   Definitions and structural lemmas for Slice Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/SliceBounds.lean

import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
import Definitions.hex_ad.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bNormHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds MinimumGrowthBounds FractionalSliceDomains
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace SliceBounds
variable {r : ℕ} (X : Data E r)
end SliceBounds
end ReciprocityTheory.ChartRestriction.G.FD


