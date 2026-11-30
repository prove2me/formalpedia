-- Prove2me | Definitions.hex_2a.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
-- name    : Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:22.513125+00:00
-- url     : https://prove2.me/theorems/2a9628e9-545f-5f23-9017-8fa819c45db9
-- title:
--   Mm Mul Series
-- statement:
--   Definitions and structural lemmas for Mm Mul Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MmMulSeries.lean

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace RootsP
variable {C : Type} [Field C] {V : VF C}
end RootsP
end Formalism.L2.FormalSeriesBounds


