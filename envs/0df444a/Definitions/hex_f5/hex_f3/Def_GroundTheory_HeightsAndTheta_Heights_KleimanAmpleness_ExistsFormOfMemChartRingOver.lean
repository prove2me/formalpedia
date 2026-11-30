-- Prove2me | Definitions.hex_f5.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsFormOfMemChartRingOver
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsFormOfMemChartRingOver
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:54.361765+00:00
-- url     : https://prove2.me/theorems/f5f394b3-d601-585e-878e-256b367298da
-- title:
--   Exists Form Of Mem Chart Ring Over
-- statement:
--   Definitions and structural lemmas for Exists Form Of Mem Chart Ring Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean

import Mathlib
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
section Forms
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [Algebra S Ω]
end Forms
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


