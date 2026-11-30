-- Prove2me | Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:35:44.204816+00:00
-- url     : https://prove2.me/theorems/d65eb901-973c-59a3-b41a-d88d1de2436f
-- title:
--   Common Eigenvector Third
-- statement:
--   Definitions and structural lemmas for Common Eigenvector Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean

import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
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
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
end Formalism.MainNotions.FormalGroupSystem.Pf


