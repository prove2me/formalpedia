-- Prove2me | Definitions.hex_28.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfParts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:57.047843+00:00
-- url     : https://prove2.me/theorems/2876e977-cd82-53fc-be40-52aa84543cb6
-- title:
--   Head Top Of Parts
-- statement:
--   Definitions and structural lemmas for Head Top Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadTopOfParts.lean

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadVectorOfParts
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P
def PBI.HeadTopOfParts : Prop := PBI.HighestUnipotentIntegral → PBI.Exh → PBI.HeadWeightAt → KB.HeadTop
end Formalism.FourierDecayAlt.P


