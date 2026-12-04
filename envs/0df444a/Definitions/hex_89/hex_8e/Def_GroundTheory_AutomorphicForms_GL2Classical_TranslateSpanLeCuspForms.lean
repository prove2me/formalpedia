-- Prove2me | Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
-- name    : GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:05:09.868689+00:00
-- url     : https://prove2.me/theorems/898e55be-003e-598a-94c9-cfeeed7448cc
-- title:
--   Translate Span Le Cusp Forms
-- statement:
--   Definitions and structural lemmas for Translate Span Le Cusp Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/TranslateSpanLeCuspForms.lean

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_92.hex_84.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCommute
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm Spherical
variable {N : ℕ} [NeZero N] {k : ℤ}
end GL2Classical
end
end GroundTheory.Automorphic


