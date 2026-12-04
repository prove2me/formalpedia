-- Prove2me | Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:07:45.519403+00:00
-- url     : https://prove2.me/theorems/20133661-35ce-5d54-8304-5a53ea8eaecd
-- title:
--   Standard Pairing Of Heads
-- statement:
--   Definitions and structural lemmas for Standard Pairing Of Heads, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingOfHeads.lean

import Definitions.hex_6e.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfParts
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBO
open Formalism.FourierDecayAlt
def PStdOfHeads : Prop := KB.RadHead → KB.HeadTop → KB.PStd
end Formalism.FourierDecayAlt.P.PBO


