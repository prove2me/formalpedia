-- Prove2me | Definitions.hex_fb.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XBaseMemMIdealOverGraph
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XBaseMemMIdealOverGraph
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:43:58.6556+00:00
-- url     : https://prove2.me/theorems/fbf4aec7-7551-5f54-9654-6e2ac834e39a
-- title:
--   XBase Mem MIdeal Over Graph
-- statement:
--   Definitions and structural lemmas for XBase Mem MIdeal Over Graph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XBaseMemMIdealOverGraph.lean

import Mathlib
import Definitions.hex_ca.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTail
import Definitions.hex_a3.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerRest
import Definitions.hex_5a.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerSide
import Definitions.hex_cc.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerLast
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
section Zero
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
end Zero
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


