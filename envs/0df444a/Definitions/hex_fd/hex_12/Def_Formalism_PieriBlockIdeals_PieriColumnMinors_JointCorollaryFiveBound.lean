-- Prove2me | Definitions.hex_fd.hex_12.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_JointCorollaryFiveBound
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_JointCorollaryFiveBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-24T22:31:10.072793+00:00
-- url     : https://prove2.me/theorems/fd120e40-a61a-44f9-805c-d552c9984ca0
-- title:
--   Joint Corollary Five Bound
-- statement:
--   Definitions and structural lemmas for Joint Corollary Five Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/JointCorollaryFiveBound.lean

import Mathlib
import Definitions.hex_1f.hex_dd.Def_Formalism_PieriBlockIdeals_Statement
import Definitions.hex_a2.hex_3b.Def_Formalism_PieriBlockIdeals_StatementC
import Definitions.hex_c4.hex_d0.Def_Formalism_PieriBlockIdeals_JointCW5
import Definitions.hex_71.hex_82.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LabelSumNeedsLeFalse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent
open Formalism.RankGapBounds.ChebyshevFactorialBounds
end Formalism.CohomologicalDescent


