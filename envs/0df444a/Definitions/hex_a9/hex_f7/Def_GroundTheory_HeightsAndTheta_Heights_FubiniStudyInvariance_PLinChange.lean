-- Prove2me | Definitions.hex_a9.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PLinChange
-- name    : GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PLinChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:25:02.50879+00:00
-- url     : https://prove2.me/theorems/a9f78a42-0122-533c-a011-92395e56b85d
-- title:
--   PLin Change
-- statement:
--   Definitions and structural lemmas for PLin Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PLinChange.lean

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


