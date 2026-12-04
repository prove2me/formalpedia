-- Prove2me | Definitions.hex_bd.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SqSplitOf
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SqSplitOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:17:58.278016+00:00
-- url     : https://prove2.me/theorems/bd599d62-f9fc-57d4-96fe-b7178152c763
-- title:
--   Sq Split Of
-- statement:
--   Definitions and structural lemmas for Sq Split Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/SqSplitOf.lean

import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_ExistsNOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
namespace Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs


