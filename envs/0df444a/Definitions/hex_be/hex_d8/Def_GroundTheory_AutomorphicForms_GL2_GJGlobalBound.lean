-- Prove2me | Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:29.068635+00:00
-- url     : https://prove2.me/theorems/bed825c4-5518-576a-83f8-a05e4ed6dcf0
-- title:
--   GJGlobal Bound
-- statement:
--   Definitions and structural lemmas for GJGlobal Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalBound.lean

import Mathlib
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n
end GJGlobal
end
end GroundTheory.Automorphic


