-- Prove2me | Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
-- name    : GroundTheory_AutomorphicForms_AnisotropicHeight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:42:58.65338+00:00
-- url     : https://prove2.me/theorems/24869f07-2d02-4ff3-9857-78884ccec03c
-- title:
--   Anisotropic Height
-- statement:
--   Definitions and structural lemmas for Anisotropic Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean

import Mathlib
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix Filter
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace Anisotropic
section Local
variable {F : Type*} [NormedField F] {N m d : ℕ}
variable {K : Type*} [Field K] [Algebra K F]
end Local
variable {K : Type*} [Field K] [NumberField K] {N m d : ℕ}
end Anisotropic
end
end GroundTheory.Automorphic


