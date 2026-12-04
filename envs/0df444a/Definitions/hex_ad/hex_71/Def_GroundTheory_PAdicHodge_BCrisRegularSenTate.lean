-- Prove2me | Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
-- name    : GroundTheory_PAdicHodge_BCrisRegularSenTate
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:57:41.624651+00:00
-- url     : https://prove2.me/theorems/ad71ad51-2871-5a7a-822a-1f0e59096efd
-- title:
--   BCris Regular Sen Tate
-- statement:
--   Definitions and structural lemmas for BCris Regular Sen Tate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularSenTate.lean

import Mathlib
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Definitions.hex_91.hex_fc.Def_GroundTheory_PAdicHodge_SenTateCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Module
variable {p : ℕ} [hp : Fact p.Prime]
namespace ACris
end ACris
end GroundTheory.PAdicHodge


