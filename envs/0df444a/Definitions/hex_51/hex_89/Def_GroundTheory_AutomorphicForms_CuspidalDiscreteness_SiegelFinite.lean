-- Prove2me | Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:32:08.675069+00:00
-- url     : https://prove2.me/theorems/51895335-b554-5e08-8e8a-d97f4f17a4b8
-- title:
--   Siegel Finite
-- statement:
--   Definitions and structural lemmas for Siegel Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end CuspidalSpectrum
end
end GroundTheory.Automorphic


