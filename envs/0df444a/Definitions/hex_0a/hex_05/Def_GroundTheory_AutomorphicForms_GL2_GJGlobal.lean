-- Prove2me | Definitions.hex_0a.hex_05.Def_GroundTheory_AutomorphicForms_GL2_GJGlobal
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:42:05.668726+00:00
-- url     : https://prove2.me/theorems/0a051ba4-3649-5743-a1e0-d86f5b47a22d
-- title:
--   GJGlobal
-- statement:
--   Definitions and structural lemmas for GJGlobal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobal.lean

import Mathlib
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate Asymptotics
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end GJGlobal
end
end GroundTheory.Automorphic


