-- Prove2me | Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
-- name    : GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:10:48.908082+00:00
-- url     : https://prove2.me/theorems/d8aef0d7-f7a9-4fe9-b06f-d211777a3595
-- title:
--   Euler Factors Inverse
-- statement:
--   Definitions and structural lemmas for Euler Factors Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsInverse.lean

import Mathlib
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace InfinitePlace.Completion Complex
open scoped Real
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global


