-- Prove2me | Definitions.hex_c5.hex_12.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_EulerCharacteristicHolds
-- name    : Formalism_FrobeniusContraction_FrobeniusContractionProofs_EulerCharacteristicHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:46:56.127317+00:00
-- url     : https://prove2.me/theorems/c5128a6e-2dab-4bb9-a6b0-352ffc268028
-- title:
--   Euler Characteristic Holds
-- statement:
--   Definitions and structural lemmas for Euler Characteristic Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/EulerCharacteristicHolds.lean

import Definitions.hex_41.hex_3e.Def_Formalism_FrobeniusContraction_EulerC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.WachCohomologyFacts.PEuler
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
def len (P Q : Submodule K M) : ℕ∞ := Module.length K (↥P ⧸ Q.comap P.subtype)
end Formalism.WachCohomologyFacts.PEuler


