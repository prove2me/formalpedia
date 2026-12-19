-- Prove2me | Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:14:17.759591+00:00
-- url     : https://prove2.me/theorems/0c286e73-dd6f-57ca-a489-76763848eee8
-- title:
--   Finite Level
-- statement:
--   Definitions and structural lemmas for Finite Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevel.lean

import Mathlib
import Definitions.hex_71.hex_9f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ContinuousWhittakerOneRconvIntertwiner
import Definitions.hex_8a.hex_20.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_ExistsEqAlgebraMapOfIsSelfAdjoint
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
namespace MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
end MultiplicityOne
end
end GroundTheory.Automorphic


