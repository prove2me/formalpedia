-- Prove2me | Definitions.hex_6e.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfParts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:40.268307+00:00
-- url     : https://prove2.me/theorems/6ea89d91-87b0-5833-9072-02e56a042708
-- title:
--   Standard Pairing Of Parts
-- statement:
--   Definitions and structural lemmas for Standard Pairing Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingOfParts.lean

import Definitions.hex_d8.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordCorrespondence
import Definitions.hex_aa.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousHsInner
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
def PStdOfParts : Prop := KB.RadHead → KB.HeadTop → FormOne → ZetaNormExists → KB.PStd
end Formalism.FourierDecayAlt.P.PBO


