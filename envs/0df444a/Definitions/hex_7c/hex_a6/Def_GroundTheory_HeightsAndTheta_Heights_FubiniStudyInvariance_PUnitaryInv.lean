-- Prove2me | Definitions.hex_7c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PUnitaryInv
-- name    : GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PUnitaryInv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:28:47.064988+00:00
-- url     : https://prove2.me/theorems/7ca62702-47ac-5490-9fec-ae5d009c921c
-- title:
--   PUnitary Inv
-- statement:
--   Definitions and structural lemmas for PUnitary Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PUnitaryInv.lean

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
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
end
end GroundTheory.Heights₂.Heights


