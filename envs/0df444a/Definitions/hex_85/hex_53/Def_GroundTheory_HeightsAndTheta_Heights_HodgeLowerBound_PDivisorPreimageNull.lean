-- Prove2me | Definitions.hex_85.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PDivisorPreimageNull
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PDivisorPreimageNull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:25:41.992422+00:00
-- url     : https://prove2.me/theorems/8553f42f-e296-58f4-adbf-c3359473ce86
-- title:
--   PDivisor Preimage Null
-- statement:
--   Definitions and structural lemmas for PDivisor Preimage Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PDivisorPreimageNull.lean

import Mathlib
import Definitions.hex_73.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDivisorPreimageNull
import Definitions.hex_db.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsParamImageNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Set
open ReciprocityTheory.AnForm.A (coordDiv)
end GroundTheory.Heights₂.Heights.LowerBoundFree


