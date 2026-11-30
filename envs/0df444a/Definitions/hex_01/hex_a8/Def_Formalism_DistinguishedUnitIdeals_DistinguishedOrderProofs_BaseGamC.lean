-- Prove2me | Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T20:16:58.286097+00:00
-- url     : https://prove2.me/theorems/01a8fb2d-e73d-5abd-80f3-1d55a509e402
-- title:
--   Base Gam C
-- statement:
--   Definitions and structural lemmas for Base Gam C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/BaseGamC.lean

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.E
open PowerSeries
namespace PhiGammaCoboundaries
section
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
end
end PhiGammaCoboundaries
end Formalism.ExponentWindows.E


