-- Prove2me | Definitions.hex_51.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchNormalisation
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchNormalisation
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:41:15.474925+00:00
-- url     : https://prove2.me/theorems/51f7d45d-a46f-41f9-9dcc-9a1ffe8886b8
-- title:
--   PBranch Normalisation
-- statement:
--   Definitions and structural lemmas for PBranch Normalisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBranchNormalisation.lean

import Mathlib
import Definitions.hex_50.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchNormalisation
import Definitions.hex_ea.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchGermDimOne
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchPlace
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSameOrderBranchesMeet
import Definitions.hex_9b.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaceHasBranch
import Definitions.hex_55.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StOrdDeterminesPlace
import Definitions.hex_80.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveResidueDegree
import Definitions.hex_6e.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StOrdFiniteNonZeroDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial ComplexSets Filter Topology
end GroundTheory.Heights₂.Heights


