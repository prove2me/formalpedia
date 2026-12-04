-- Prove2me | Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:34:31.376905+00:00
-- url     : https://prove2.me/theorems/97f766f0-0ec1-5346-965d-3e815cd58d04
-- title:
--   GJGlobal Theta
-- statement:
--   Definitions and structural lemmas for GJGlobal Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalTheta.lean

import Mathlib
import Definitions.hex_8a.hex_e5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalSingular
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
import Definitions.hex_30.hex_28.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeSummable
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
section Continuity
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n
end Continuity
section Symmetry
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n
end Symmetry
end GJGlobal
end
end GroundTheory.Automorphic


