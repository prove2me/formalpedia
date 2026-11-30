-- Prove2me | Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:44:44.891109+00:00
-- url     : https://prove2.me/theorems/1550133f-623c-4af6-bd3e-6f48a87221ef
-- title:
--   Ground Theory
-- statement:
--   Definitions and structural lemmas for Ground Theory, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GroundTheory.lean

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows
open PowerSeries
section Helpers
variable {O : Type} [CommRing O] [IsDomain O]
end Helpers
end Formalism.ExponentWindows


