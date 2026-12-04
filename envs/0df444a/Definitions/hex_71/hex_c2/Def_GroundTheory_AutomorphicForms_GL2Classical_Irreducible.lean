-- Prove2me | Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
-- name    : GroundTheory_AutomorphicForms_GL2Classical_Irreducible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:16:25.658585+00:00
-- url     : https://prove2.me/theorems/71c28082-ee02-5d69-88f2-bfd2d75e8b58
-- title:
--   Irreducible
-- statement:
--   Definitions and structural lemmas for Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Irreducible.lean

import Mathlib
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
local notation "𝕢₁" => Function.Periodic.qParam 1
variable {N : ℕ} [NeZero N] {k : ℤ}
end GL2Classical
end
end GroundTheory.Automorphic


