-- Prove2me | Definitions.hex_e1.hex_a3.Def_GroundTheory_GlobalFields_TateThesis_TateMainUnique
-- name    : GroundTheory_GlobalFields_TateThesis_TateMainUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:06:07.781145+00:00
-- url     : https://prove2.me/theorems/e1a3fa54-4f1d-5f35-a99a-9d83888d5735
-- title:
--   Tate Main Unique
-- statement:
--   Definitions and structural lemmas for Tate Main Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMainUnique.lean

import Mathlib
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology Filter Complex Set
open scoped NumberField.AdeleRing
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
end
end GroundTheory.Global


