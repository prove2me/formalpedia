-- Prove2me | Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:16.967249+00:00
-- url     : https://prove2.me/theorems/a38613b7-2bb3-50e6-804a-8a0325bec27b
-- title:
--   Siegel Count
-- statement:
--   Definitions and structural lemmas for Siegel Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end CuspidalSpectrum
end
end GroundTheory.Automorphic


