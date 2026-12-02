-- Prove2me | Definitions.hex_27.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Assembly
-- name    : GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Assembly
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T11:58:12.634913+00:00
-- url     : https://prove2.me/theorems/2767bf4a-47ba-522e-89d5-7bab8bea4a26
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/Assembly.lean

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_a9.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PLinChange
import Definitions.hex_63.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PRadial
import Definitions.hex_19.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbChart
import Definitions.hex_53.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbEq
import Definitions.hex_2a.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PChartIndep
import Definitions.hex_cd.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbUnitary
import Definitions.hex_7c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PUnitaryInv
import Definitions.hex_a2.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PFormIntegral
import Definitions.hex_37.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PPairMk
import Definitions.hex_6b.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PInnerSelf
import Definitions.hex_67.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_L2Inner
import Definitions.hex_c2.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_DiagUnitary
import Definitions.hex_d9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PParseval
import Definitions.hex_fc.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PDefinite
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
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
namespace FSInv
open CP
end FSInv
namespace CP
variable {N : ℕ}
end CP
end
end GroundTheory.Heights₂.Heights


