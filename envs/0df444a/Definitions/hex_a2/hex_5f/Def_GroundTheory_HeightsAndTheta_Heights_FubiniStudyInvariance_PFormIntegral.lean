-- Prove2me | Definitions.hex_a2.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PFormIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PFormIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:29:28.687047+00:00
-- url     : https://prove2.me/theorems/a25f1464-30c6-42ef-975b-df8d54cc2b9d
-- title:
--   PForm Integral
-- statement:
--   Definitions and structural lemmas for PForm Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PFormIntegral.lean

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


