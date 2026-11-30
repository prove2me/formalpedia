-- Prove2me | Definitions.hex_10.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCurveBranchLength
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCurveBranchLength
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:22:37.790366+00:00
-- url     : https://prove2.me/theorems/102b257e-6f4c-48d8-b2be-134855fa1de1
-- title:
--   PCurve Branch Length
-- statement:
--   Definitions and structural lemmas for PCurve Branch Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PCurveBranchLength.lean

import Mathlib
import Definitions.hex_a3.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveBranchLength
import Definitions.hex_04.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveNormalisationLength
import Definitions.hex_50.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchNormalisation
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


