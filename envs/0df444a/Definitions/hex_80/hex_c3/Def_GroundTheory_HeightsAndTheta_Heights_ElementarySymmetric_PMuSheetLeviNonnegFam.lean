-- Prove2me | Definitions.hex_80.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuSheetLeviNonnegFam
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuSheetLeviNonnegFam
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:50:22.072226+00:00
-- url     : https://prove2.me/theorems/80c318b7-c2b5-5f65-9444-f00feedbdf48
-- title:
--   PMu Sheet Levi Nonneg Fam
-- statement:
--   Definitions and structural lemmas for PMu Sheet Levi Nonneg Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuSheetLeviNonnegFam.lean

import Mathlib
import Definitions.hex_5e.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StMuSheetLeviNonnegFam
import Definitions.hex_31.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuSheetLeviNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.A (coordDiv)
end GroundTheory.Heights₂.Heights.NineStatements


