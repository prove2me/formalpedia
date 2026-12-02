-- Prove2me | Definitions.hex_6a.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNef
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNef
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:08.578401+00:00
-- url     : https://prove2.me/theorems/6a683fbc-ff73-57f0-9b1f-4d9e713caa7d
-- title:
--   Kleiman Nef
-- statement:
--   Definitions and structural lemmas for Kleiman Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/KleimanNef.lean

import Mathlib
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_01.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GeoNum
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
noncomputable section
namespace KleimanNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end KleimanNef
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


