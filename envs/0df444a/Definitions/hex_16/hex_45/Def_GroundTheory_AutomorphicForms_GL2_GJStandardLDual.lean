-- Prove2me | Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLDual
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:08:01.479496+00:00
-- url     : https://prove2.me/theorems/1645a3d3-e104-5592-8128-6e06ab6b48c0
-- title:
--   GJStandard LDual
-- statement:
--   Definitions and structural lemmas for GJStandard LDual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLDual.lean

import Mathlib
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GroundTheory.Automorphic
noncomputable section
namespace GJStandardL
open GodementJacquet GLnLocal Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
end GJStandardL
end
end GroundTheory.Automorphic


