-- Prove2me | Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
-- name    : Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:29:07.959671+00:00
-- url     : https://prove2.me/theorems/dc851d48-5e28-460f-a5c6-61e98f85993a
-- title:
--   Cut Kap D
-- statement:
--   Definitions and structural lemmas for Cut Kap D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_KapDLemmaBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.DIV.CutKapD
open Finset ConditionalKappaBounds.KapD
def bbF (m : ℕ) (b : Fin m → ℚ) (n : ℕ) : ℚ := if h : n < m then b ⟨n, h⟩ else 0
end Formalism.MainNotions.DIV.CutKapD


