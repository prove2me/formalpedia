-- Prove2me | Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
-- name    : GroundTheory_GlobalFields_Artin_OneDimL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:09.381402+00:00
-- url     : https://prove2.me/theorems/d97b1f98-004d-5474-a4ed-b3817788e082
-- title:
--   One Dim L
-- statement:
--   Definitions and structural lemmas for One Dim L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDimL.lean

import Mathlib
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
section Average
variable {G : Type*} [Group G]
end Average
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
end
end GroundTheory.Global


