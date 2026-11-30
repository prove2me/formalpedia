-- Prove2me | Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:21.89138+00:00
-- url     : https://prove2.me/theorems/baec6647-2d3a-5d96-b021-e060148489cb
-- title:
--   PVeronese Gen Deg
-- statement:
--   Definitions and structural lemmas for PVeronese Gen Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter fwdDiff
open scoped Pointwise
noncomputable section
namespace VeroneseGenDeg
def hilbPoly (D : ℕ) : Polynomial ℚ :=
  (Polynomial.preHilbertPoly ℚ D 0).comp (Polynomial.C 2 * Polynomial.X)
end VeroneseGenDeg
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


