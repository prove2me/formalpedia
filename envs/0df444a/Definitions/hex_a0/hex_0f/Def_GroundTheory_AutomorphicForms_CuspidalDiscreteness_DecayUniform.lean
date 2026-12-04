-- Prove2me | Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:21:33.311192+00:00
-- url     : https://prove2.me/theorems/a00ff2c5-0a71-52dc-bef1-56f84dcfa001
-- title:
--   Decay Uniform
-- statement:
--   Definitions and structural lemmas for Decay Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DecayUniform.lean

import Mathlib
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
end CuspidalSpectrum
end
end GroundTheory.Automorphic


