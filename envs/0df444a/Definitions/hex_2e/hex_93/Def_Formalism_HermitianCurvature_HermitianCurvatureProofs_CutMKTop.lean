-- Prove2me | Definitions.hex_2e.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:16:53.918081+00:00
-- url     : https://prove2.me/theorems/2e939679-4f54-5e1c-9b96-a1696d1551e4
-- title:
--   Cut MKTop
-- statement:
--   Definitions and structural lemmas for Cut MKTop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMKTop.lean

import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
import Definitions.hex_15.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopBump
import Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMK
end Formalism.FourierDecayAlt.P.CutMK


