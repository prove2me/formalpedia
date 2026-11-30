-- Prove2me | Definitions.hex_ed.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiHomogRename
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiHomogRename
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:52:46.065286+00:00
-- url     : https://prove2.me/theorems/eda2f7ae-c367-53a2-86ad-118e3ef6e7f8
-- title:
--   Is Multi Homog Rename
-- statement:
--   Definitions and structural lemmas for Is Multi Homog Rename, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiHomogRename.lean

import Mathlib
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
namespace RowChartAct
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
end RowChartAct
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


