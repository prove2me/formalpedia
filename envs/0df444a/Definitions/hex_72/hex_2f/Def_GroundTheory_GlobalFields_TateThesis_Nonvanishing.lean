-- Prove2me | Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
-- name    : GroundTheory_GlobalFields_TateThesis_Nonvanishing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:45:58.539714+00:00
-- url     : https://prove2.me/theorems/722f0a30-d0d2-5198-a9ae-0146c217c076
-- title:
--   Nonvanishing
-- statement:
--   Definitions and structural lemmas for Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean

import Mathlib
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Asymptotics
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global


