-- Prove2me | Definitions.hex_ab.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PZetaFactor
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PZetaFactor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:57.326911+00:00
-- url     : https://prove2.me/theorems/ab8cf680-9567-5dda-be6c-bdfa53f95237
-- title:
--   PZeta Factor
-- statement:
--   Definitions and structural lemmas for PZeta Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PZetaFactor.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


