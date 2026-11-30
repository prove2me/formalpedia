-- Prove2me | Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:07:57.715955+00:00
-- url     : https://prove2.me/theorems/6f7908c0-327f-5e6e-a9d7-86cefdffe752
-- title:
--   Uniform
-- statement:
--   Definitions and structural lemmas for Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
abbrev finPart (g : AdelicGLn.AdelicGL K n) : AdelicGLn.FiniteAdelicGL K n :=
  (AdelicGLn.prodEquiv K n g).2
end AutomorphicForm
end
end GroundTheory.Automorphic


