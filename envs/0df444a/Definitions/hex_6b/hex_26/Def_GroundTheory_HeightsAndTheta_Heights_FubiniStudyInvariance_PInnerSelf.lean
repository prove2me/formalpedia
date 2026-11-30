-- Prove2me | Definitions.hex_6b.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PInnerSelf
-- name    : GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PInnerSelf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:24:36.167646+00:00
-- url     : https://prove2.me/theorems/6b263939-e303-47f3-9a95-55d08a7de5c0
-- title:
--   PInner Self
-- statement:
--   Definitions and structural lemmas for PInner Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PInnerSelf.lean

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


