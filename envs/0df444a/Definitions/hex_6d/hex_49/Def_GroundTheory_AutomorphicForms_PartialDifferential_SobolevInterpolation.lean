-- Prove2me | Definitions.hex_6d.hex_49.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevInterpolation
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_SobolevInterpolation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T00:46:13.618168+00:00
-- url     : https://prove2.me/theorems/6d495a9f-9a00-4617-9c07-96052b629176
-- title:
--   Sobolev Interpolation
-- statement:
--   Definitions and structural lemmas for Sobolev Interpolation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevInterpolation.lean

import Mathlib
import Definitions.hex_0f.hex_f9.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevFriedrichs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
end
end GroundTheory.Automorphic.Sobolev


