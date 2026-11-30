-- Prove2me | Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
-- name    : GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:31:07.414462+00:00
-- url     : https://prove2.me/theorems/eb2dd9f5-1b48-4a9f-9df1-06897d3400aa
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/CountingLowerBound/Assembly.lean

import Mathlib
import Definitions.hex_96.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Statements
import Definitions.hex_0a.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PReductionSmallLast
import Definitions.hex_60.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PReductionSmallFirst
import Definitions.hex_3e.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PInteriorDichotomy
import Definitions.hex_cc.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PAvoidMatrixLemma
import Definitions.hex_d6.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMinkowskiCovolumeBound
import Definitions.hex_76.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PCuspWeightBound
import Definitions.hex_b1.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PShortVectorsOrthogonal
import Definitions.hex_df.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PPackingCount
import Definitions.hex_ab.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMeanCountBound
import Definitions.hex_5b.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PTailBound
import Definitions.hex_c6.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMeanLogPlus
import Definitions.hex_58.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMeanCuspWeight
import Definitions.hex_ae.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PTelescopeMetric
import Definitions.hex_4f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PLimitInEpsilon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBound
universe u
end GroundTheory.Heights₂.Heights.LowerBound


