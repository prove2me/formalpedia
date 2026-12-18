-- Prove2me | Definitions.hex_c4.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SiegelWeilUnitaryConvergent2
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SiegelWeilUnitaryConvergent2
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T11:33:00.006886+00:00
-- url     : https://prove2.me/theorems/c4c70274-2c0b-575e-9fa5-6c0153e41384
-- title:
--   Siegel Weil Unitary Convergent2
-- statement:
--   Definitions and structural lemmas for Siegel Weil Unitary Convergent2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/SiegelWeilUnitaryConvergent2.lean

import Mathlib
import Definitions.hex_57.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FinitelyManyWithInfinitesimalCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Fc.S0
structure GeneralHypV : Prop extends GeneralHypU where
  siegelWeilUnitaryConvergent2 : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent
end GlobalTheory.Fc.S0


