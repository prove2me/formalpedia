-- Prove2me | Definitions.hex_e6.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVarIntGraphX
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVarIntGraphX
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:23.103458+00:00
-- url     : https://prove2.me/theorems/e6d3ebbd-5e1e-560d-95c9-fe46b50594ff
-- title:
--   PVar Int Graph X
-- statement:
--   Definitions and structural lemmas for PVar Int Graph X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PVarIntGraphX.lean

import Mathlib
import Definitions.hex_22.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StVarIntGraphCompact
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Definitions.hex_c0.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongPolyLimit
import Definitions.hex_5a.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PIntegralIndep
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Theorems.hex_84.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_linForm_single_50b347f8c25b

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
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology Matrix
open scoped ContDiff
open GroundTheory.Heights₂.Heights (varInt SmoothNear localMult linEval linForm linForm_single)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet)
end GroundTheory.Heights₂.Heights.Targets


