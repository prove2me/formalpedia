-- Prove2me | Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:41:40.278339+00:00
-- url     : https://prove2.me/theorems/efa97583-aef3-5cfd-a7d3-aaca96dc6ba9
-- title:
--   Norm One
-- statement:
--   Definitions and structural lemmas for Norm One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/NormOne.lean

import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Polynomial
namespace Formalism.L2.PairingIndexBounds.Eq.J
section Abstract
variable {E : Type} [Field E] [CharZero E] [StarRing E]
def cay (s : E) (t : ℕ) : E := (1 + t * s) / (1 - t * s)
end Abstract
open Formalism.BasicNotions Formalism.MainNotions NumberField
end Formalism.L2.PairingIndexBounds.Eq.J


