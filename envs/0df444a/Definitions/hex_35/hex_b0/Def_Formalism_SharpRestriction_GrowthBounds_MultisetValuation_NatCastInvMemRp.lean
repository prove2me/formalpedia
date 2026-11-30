-- Prove2me | Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:08:41.096975+00:00
-- url     : https://prove2.me/theorems/35b0bf09-49ac-422f-8b55-d6f84cf2bbfb
-- title:
--   Nat Cast Inv Mem Rp
-- statement:
--   Definitions and structural lemmas for Nat Cast Inv Mem Rp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Pi
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
end Pi
end Formalism.MainNotions.FormalGroupSystem.Pf


