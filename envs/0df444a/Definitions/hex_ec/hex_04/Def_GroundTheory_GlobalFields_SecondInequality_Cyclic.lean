-- Prove2me | Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
-- name    : GroundTheory_GlobalFields_SecondInequality_Cyclic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:09:07.614674+00:00
-- url     : https://prove2.me/theorems/ec0446fd-df99-5368-b470-dd0efe988a8f
-- title:
--   Cyclic
-- statement:
--   Definitions and structural lemmas for Cyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Cyclic.lean

import Mathlib
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_9e.hex_dc.Def_GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm
import Definitions.hex_ff.hex_f9.Def_GroundTheory_GlobalFields_SecondInequality_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module
universe u
section
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
end
end GroundTheory.Global


