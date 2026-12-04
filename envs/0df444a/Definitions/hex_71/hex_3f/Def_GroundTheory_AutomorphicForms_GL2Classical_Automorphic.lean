-- Prove2me | Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
-- name    : GroundTheory_AutomorphicForms_GL2Classical_Automorphic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:26:37.67019+00:00
-- url     : https://prove2.me/theorems/713f98f6-f0b1-5e66-bd48-21de764bf805
-- title:
--   Automorphic
-- statement:
--   Definitions and structural lemmas for Automorphic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Automorphic.lean

import Mathlib
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_93.hex_58.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspConverse
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
end GL2Classical
end
end GroundTheory.Automorphic


